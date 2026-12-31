"""Python and C# code that calls a library made with Kaelo."""
from __future__ import annotations

import hashlib
import json
import keyword
from pathlib import Path

from core.layout import CS_TYPES, CT_TYPES, INT_TYPES, public, type_size_align
from core.types import args_of, is_a, is_fn_ptr_type, is_ptr, items_of, parse_fn_ptr_type, slice_elem, vec_elem


def _export_functions(typed):
    fns = []
    raw_names: dict[str, int] = {}
    for canonical in typed.function_order:
        tf = typed.functions.get(canonical)
        if tf is None:
            continue
        if not any(a.name == "export_c" for a in tf.ast.attributes):
            continue
        raw = tf.ast.name
        raw_names[raw] = raw_names.get(raw, 0) + 1
        params = []
        for p in tf.ast.params:
            pt = tf.param_types.get(p.node_id, p.type)
            params.append({"name": p.name, "mode": p.mode or "", "type": pt})
        ret = None
        if tf.ast.return_type is not None:
            res_id = tf.result_decl_id
            ret = tf.decl_types.get(res_id, tf.ast.return_type)
        fns.append({"canonical": canonical, "raw": raw, "params": params, "ret": ret})
    for fn in fns:
        fn["logical"] = fn["raw"] if raw_names.get(fn["raw"], 0) == 1 else fn["canonical"]
    return fns


def _boundary_structs(typed, fns):
    needed: set[str] = set()
    for fn in fns:
        types = [p["type"] for p in fn["params"]] + ([fn["ret"]] if fn["ret"] else [])
        for t in types:
            for name in (t, slice_elem(t) or vec_elem(t)):
                if name in typed.structs:
                    needed.add(name)
    # Fields by value need their struct too, declared first (ctypes evaluates in order).
    ordered: list[str] = []

    def add(name):
        if name in ordered:
            return
        for ft in (items_of(ft) for _fn, ft in typed.structs.get(name, ())):
            if ft in typed.structs:
                add(ft)
        ordered.append(name)
    for name in sorted(needed):
        add(name)
    out = []
    used_raw: set[str] = set()
    for canonical in ordered:
        meta = typed.struct_meta.get(canonical, {})
        raw = meta.get("raw_name", canonical)
        if raw in used_raw:
            raw = canonical
        used_raw.add(raw)
        out.append({"canonical": canonical, "name": raw,
                    "fields": list(typed.structs.get(canonical, ()))})
    return out


def _cs_field_type(ftype: str, struct_by_type: dict) -> str:
    if is_a(ftype, "Array"):
        return f"Array{args_of(ftype)[1]}_{_cs_field_type(args_of(ftype)[0], struct_by_type)}"
    if is_ptr(ftype):
        return "IntPtr"
    if ftype in CS_TYPES:
        return CS_TYPES[ftype]
    if ftype in struct_by_type:
        return struct_by_type[ftype]["name"]
    raise ValueError(f"unsupported C# FFI type in bindgen: {ftype!r}")


def _cs_arrays(structs, struct_by_type: dict) -> list[str]:
    """A struct for each list of fixed length: C# has no such type that lies in place and holds any item."""
    lines, made = [], set()

    def add(typ):
        if not is_a(typ, "Array") or typ in made:
            return
        made.add(typ)
        item, count = args_of(typ)[0], int(args_of(typ)[1])
        add(item)
        name, held = _cs_field_type(typ, struct_by_type), _cs_field_type(item, struct_by_type)
        size = type_size_align(typ, {s["canonical"]: s["fields"] for s in structs})[0]
        # What may go through registers shows each item, so that .NET passes it as C does: up to 16 bytes, and up to 4 floats on ARM.
        slots = count if size <= 32 else 1
        stored = "byte" if held == "bool" else held
        first = "ref Unsafe.AsRef(in _0)" if stored == held else "ref Unsafe.As<byte, bool>(ref Unsafe.AsRef(in _0))"
        lines.extend((
            "    [StructLayout(LayoutKind.Sequential" + f", Size = {size}" * (slots < count) + ")]", f"    public struct {name}", "    {",
            f"        private {stored} {', '.join(f'_{i}' for i in range(slots))};",
            f"        public const int Length = {count};",
            f"        public ref {held} this[int i] => ref MemoryMarshal.CreateSpan({first}, {count})[i];",
            "    }", ""))
    for s in structs:
        for _name, typ in s["fields"]:
            add(typ)
    return lines


def _ct_field_type(ftype: str, struct_by_type: dict) -> str:
    if is_a(ftype, "Array"):
        return f"({_ct_field_type(args_of(ftype)[0], struct_by_type)} * {args_of(ftype)[1]})"
    if is_ptr(ftype):
        return "ctypes.c_void_p"
    if ftype in CT_TYPES:
        return CT_TYPES[ftype]
    if ftype in struct_by_type:
        return struct_by_type[ftype]["name"]
    raise ValueError(f"unsupported Python ctypes FFI type in bindgen: {ftype!r}")


def _param_type_name(ftype: str, struct_by_type: dict, cs: bool):
    sl = slice_elem(ftype)
    if sl is not None:
        inner = _cs_field_type(sl, struct_by_type) if cs else _ct_field_type(sl, struct_by_type)
        return ("slice", sl, inner)
    if is_fn_ptr_type(ftype):
        parsed = parse_fn_ptr_type(ftype)
        if parsed is not None:
            return ("callback", ftype, parsed)
    if is_ptr(ftype) or ftype in CS_TYPES or ftype in struct_by_type:
        return ("scalar", ftype, _cs_field_type(ftype, struct_by_type) if cs
                else _ct_field_type(ftype, struct_by_type))
    raise ValueError(f"bindgen cannot expose parameter type {ftype!r}; "
                     "use scalars, @repr_c structs, slices or callbacks")


def _ct_cb_type(parsed, struct_by_type: dict) -> str:
    ptypes, ret = parsed
    ct_ret = "None" if ret == "void" else _ct_field_type(ret, struct_by_type)
    ct_args = [_ct_field_type(pt, struct_by_type) for pt in ptypes]
    return f"ctypes.CFUNCTYPE({', '.join([ct_ret] + ct_args)})"


def _abi_hash(fns, structs, gate_info, exports):
    meta = {
        "abi_version": "0.5",
        "gate_enabled": bool(gate_info.get("enabled")),
        "open_session": gate_info.get("open_session"),
        "close_session": gate_info.get("close_session"),
        "handshake_key": gate_info.get("handshake_key"),
        "challenge": gate_info.get("challenge"),
        "exports": exports,
        "functions": [
            {"logical": fn["logical"], "canonical": fn["canonical"],
             "params": fn["params"], "ret": fn["ret"]}
            for fn in fns
        ],
        "structs": {s["canonical"]: [[n, t] for n, t in s["fields"]] for s in structs},
    }
    blob = json.dumps(meta, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()


def _cs_call(call, ret, takes_stops, before) -> list[str]:
    if not takes_stops:
        return [f"{before}{'return ' * (ret is not None)}{call};"]
    return [f"{before}{'var result = ' * (ret is not None)}{call};", f"{before}WentWell();", *[f"{before}return result;"] * (ret is not None)]


CS_KEYWORDS = frozenset("""abstract as base bool break byte case catch char checked class const continue
decimal default delegate do double else enum event explicit extern false finally fixed float for foreach goto
if implicit in int interface internal is lock long namespace new null object operator out override params private
protected public readonly ref return sbyte sealed short sizeof stackalloc static string struct switch this throw
true try typeof uint ulong unchecked unsafe ushort using virtual void volatile while""".split())


def _py_name(name: str) -> str:
    return name + "_" if keyword.iskeyword(name) or name in ("ctypes", "sys", "os", "len") else name


def _cs_name(name: str) -> str:
    return "@" + name if name in CS_KEYWORDS else name


def _renamed(fns, structs, rename):
    fns = [{**f, "params": [{**p, "name": rename(p["name"])} for p in f["params"]]} for f in fns]
    return fns, [{**s, "fields": [(rename(n), t) for n, t in s["fields"]]} for s in structs]


PY_VALUES = '''
def _as_field(value):
    return tuple(map(_as_field, value)) if isinstance(value, (list, tuple)) else value

def _kind(code):
    """What the letters of ctypes, 'array' and buffers say about a number."""
    code = code.lstrip('@=<')
    return 'int' if code in tuple('bhilqn') else 'unsigned int' if code in tuple('cBHILQN') else 'float' if code in ('f', 'd') else 'bool' if code == '?' else code

def _as_array(arg, elem_ct, changed=False):
    if isinstance(arg, ctypes.Array):
        return arg
    if isinstance(arg, int):
        return (elem_ct * arg)()
    code = getattr(elem_ct, '_type_', None)
    if isinstance(arg, (list, tuple)):
        if changed and isinstance(arg, tuple):
            raise TypeError('this is changed, and a tuple cannot change: pass a list')
        if code is None:
            arr = (elem_ct * len(arg))()
            fields = elem_ct._fields_
            for i, item in enumerate(arg):
                if isinstance(item, (tuple, list)):
                    for (fname, _ft), val in zip(fields, item):
                        setattr(arr[i], fname, _as_field(val))
                elif isinstance(item, dict):
                    for fname, _ft in fields:
                        if fname in item:
                            setattr(arr[i], fname, _as_field(item[fname]))
                else:
                    arr[i] = item
            return arr
        if code in ('?', 'P') or not arg:
            return (elem_ct * len(arg))(*arg)
        arg = array.array(code, arg)  # it says so if a number does not fit
    try:
        view = memoryview(arg)
    except TypeError:
        return arg
    size = ctypes.sizeof(elem_ct)
    if view.itemsize != size or code is not None and _kind(view.format) != _kind(code):
        raise TypeError(f'these are numbers of the kind {view.format!r} with {view.itemsize} bytes, and the function takes {elem_ct.__name__}')
    if not view.c_contiguous:
        raise TypeError('the numbers do not lie one after the other: pass a copy')
    if changed and view.readonly:
        raise TypeError('this is changed, and these bytes cannot change')
    many = elem_ct * (view.nbytes // size)
    return many() if not view.nbytes else many.from_buffer_copy(view) if view.readonly else many.from_buffer(view)

def _as_int(arg, ct):
    if not isinstance(arg, ct) and ct(arg).value != arg:
        raise OverflowError(f'{arg} does not fit in {ct.__name__}')
    return arg

def _as_inout_ptr(arg, elem_ct):
    if isinstance(arg, elem_ct):
        return ctypes.byref(arg)
    if isinstance(arg, (int, float)):
        raise TypeError(f'this is changed, so pass a variable: v = ctypes.{elem_ct.__name__}({arg}), and read v.value after the call')
    return arg
'''


def _py_given(fn, struct_by_type):
    """The lines that make what C takes out of what Python gives, what the call then says, the lists to keep, and the lines that give changes back."""
    made, given, kept, back = [], [], [], []
    for i, p in enumerate(fn["params"]):
        name, changed = p["name"], p["mode"] == "inout"
        kind, base, inner = _param_type_name(p["type"], struct_by_type, cs=False)
        if kind == "slice":
            made.append(f"    _a{i} = _as_array({name}, {inner}{', True' * changed})")
            given += [f"_a{i}", f"len(_a{i})"]
            kept.append((name, f"_a{i}"))
            if changed:
                back += [f"    if isinstance({name}, list):", f"        {name}[:] = _a{i}"]
        elif kind == "callback":
            of = f"_cb_{fn['logical']}_{i}"
            made.append(f"    _c{i} = {of}({name}) if callable({name}) and not isinstance({name}, {of}) else {name}")
            given.append(f"_c{i}")
        elif kind == "scalar" and changed:
            made.append(f"    _p{i} = _as_inout_ptr({name}, {inner})")
            given.append(f"_p{i}")
        else:
            given.append(f"_as_int({name}, {inner})" if base in INT_TYPES else name)
    return made, given, kept, back


def _gen_python(fns, structs, exports, gate_info, abi_hash, dll_name, target="win64", takes_stops=True) -> str:
    fns, structs = _renamed(fns, structs, _py_name)
    struct_by_type = {s["canonical"]: s for s in structs}
    gate_enabled = bool(gate_info.get("enabled"))
    stem = Path(dll_name).stem
    system = target.partition("-")[0]  # there the library has the name that it was given, whatever its ending
    win_lib, linux_lib, macos_lib = (dll_name if system == s else stem + end for s, end in (("win64", ".dll"), ("linux", ".so"), ("macos", ".dylib")))
    L: list[str] = []
    L.append("# Generated by kaelo build --bindgen — do not edit by hand.")
    L.append("import array")
    L.append("import ctypes")
    L.append("import os")
    L.append("import sys")
    L.append("")
    L.append(f"ABI_HASH = {abi_hash!r}")
    L.append(f"GATE_ENABLED = {gate_enabled!r}")
    L.append(f"TARGET = {target!r}")
    L.append(f"LIB_WINDOWS = {win_lib!r}")
    L.append(f"LIB_LINUX = {linux_lib!r}")
    L.append(f"LIB_MACOS = {macos_lib!r}")
    L.append("DLL_NAME = LIB_WINDOWS if sys.platform == 'win32' else (LIB_MACOS if sys.platform == 'darwin' else LIB_LINUX)")
    L.append(f"OPEN_SESSION_EXPORT = {gate_info.get('open_session') if gate_enabled else None!r}")
    L.append(f"CLOSE_SESSION_EXPORT = {gate_info.get('close_session') if gate_enabled else None!r}")
    L.append(f"HANDSHAKE_KEY = {int(gate_info.get('handshake_key', 0)) if gate_enabled else 0!r}")
    L.append(f"OPEN_CHALLENGE = {int(gate_info.get('challenge', 0)) if gate_enabled else 0!r}")
    L.append(f"EXPORTS = {json.dumps(exports, ensure_ascii=False)}")
    L.append("")
    for s in structs:
        L.append(f"class {s['name']}(ctypes.Structure):")
        if not s["fields"]:
            L.append("    _fields_ = []")
        else:
            L.append("    _fields_ = [")
            for fn, ft in s["fields"]:
                L.append(f"        ({fn!r}, {_ct_field_type(ft, struct_by_type)}),")
            L.append("    ]")
        L.append("")
    L.append("_lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), DLL_NAME))")
    L.append("_lib.KaeloAbiHashV05.argtypes = []")
    L.append("_lib.KaeloAbiHashV05.restype = ctypes.c_char_p")
    L.append("if _lib.KaeloAbiHashV05() != ABI_HASH.encode('ascii'):")
    L.append("    if sys.platform == 'win32':")
    L.append("        ctypes.windll.kernel32.FreeLibrary(ctypes.c_void_p(_lib._handle))")
    L.append("    raise ImportError('Kaelo ABI mismatch: ' + DLL_NAME)")
    L.append("")
    if takes_stops:
        L.append("try:")
        L.append("    from kaelo import KaeloError  # one for all libraries")
        L.append("except ImportError:")
        L.append("    class KaeloError(RuntimeError):")
        L.append('        """The Kaelo function stopped itself: its words say why and where. What it was changing may be half done."""')
        L.append("")
        L.append("_lib.KaeloStopText.argtypes = []")
        L.append("_lib.KaeloStopText.restype = ctypes.c_char_p")
        L.append("_lib.KaeloTakeStops.argtypes = [ctypes.c_int32]")
        L.append("_lib.KaeloTakeStops.restype = None")
        L.append("_lib.KaeloTakeStops(1)")
        L.append("")
        L.append("def _went_well(result, _fn, _args):")
        L.append("    why = _lib.KaeloStopText()")
        L.append("    if why is not None:")
        L.append("        raise KaeloError(why.decode('utf-8', 'replace'))")
        L.append("    return result")
        L.append("")
    if gate_enabled:
        L.append("_open_raw = getattr(_lib, OPEN_SESSION_EXPORT)")
        L.append("_open_raw.argtypes = [ctypes.c_uint64]")
        L.append("_open_raw.restype = ctypes.c_uint64")
        L.append("_close_raw = getattr(_lib, CLOSE_SESSION_EXPORT)")
        L.append("_close_raw.argtypes = [ctypes.c_uint64]")
        L.append("_close_raw.restype = ctypes.c_int32")
        L.append("")
        L.append("def open_session(challenge=None):")
        L.append("    if not GATE_ENABLED:")
        L.append("        return 0")
        L.append("    if challenge is None:")
        L.append("        challenge = OPEN_CHALLENGE")
        L.append("    return int(_open_raw(ctypes.c_uint64(challenge & 0xFFFFFFFFFFFFFFFF)))")
        L.append("")
        L.append("def close_session(handle):")
        L.append("    if not GATE_ENABLED:")
        L.append("        return 0")
        L.append("    return int(_close_raw(ctypes.c_uint64(handle & 0xFFFFFFFFFFFFFFFF)))")
        L.append("")
    else:
        L.append("def open_session(challenge=None):")
        L.append("    return 0")
        L.append("")
        L.append("def close_session(handle):")
        L.append("    return 0")
        L.append("")
    L.append(PY_VALUES)
    L.append("class _PreallocCall:")
    L.append("    def __init__(self, raw_fn, args):")
    L.append("        self._raw_fn = raw_fn")
    L.append("        self._args = args")
    L.append("        self._session = 0")
    L.append("        if GATE_ENABLED:")
    L.append("            self._session = open_session()")
    L.append("            if self._session == 0:")
    L.append("                raise RuntimeError('open_session failed')")
    L.append("    def call(self):")
    L.append("        if GATE_ENABLED:")
    L.append("            return self._raw_fn(*self._args, self._session)")
    L.append("        return self._raw_fn(*self._args)")
    L.append("    def close(self):")
    L.append("        if GATE_ENABLED and self._session:")
    L.append("            close_session(self._session)")
    L.append("            self._session = 0")
    L.append("    def __enter__(self):")
    L.append("        return self")
    L.append("    def __exit__(self, *exc):")
    L.append("        self.close()")
    L.append("    def __del__(self):")
    L.append("        try:")
    L.append("            self.close()")
    L.append("        except Exception:")
    L.append("            pass")
    L.append("")
    for fn in fns:
        logical = fn["logical"]
        ret = fn["ret"]
        ct_ret = "None" if ret is None else _ct_field_type(ret, struct_by_type)
        raw_var = f"_raw_{logical}"
        L.append(f"{raw_var} = getattr(_lib, EXPORTS[{logical!r}])")
        argtypes = []
        for idx_p, p in enumerate(fn["params"]):
            kind, base, inner = _param_type_name(p["type"], struct_by_type, cs=False)
            if kind == "slice":
                argtypes.extend([f"ctypes.POINTER({inner})", "ctypes.c_int64"])
            elif kind == "callback":
                cb_ty_var = f"_cb_{logical}_{idx_p}"
                L.append(f"{cb_ty_var} = {_ct_cb_type(inner, struct_by_type)}")
                argtypes.append(cb_ty_var)
            elif kind == "scalar":
                argtypes.append(f"ctypes.POINTER({inner})" if p["mode"] == "inout" else inner)
            else:
                argtypes.append("ctypes.c_void_p")
        if gate_enabled:
            argtypes.append("ctypes.c_uint64")
        L.append(f"{raw_var}.argtypes = [{', '.join(argtypes)}]")
        L.append(f"{raw_var}.restype = {ct_ret}")
        if takes_stops:
            L.append(f"{raw_var}.errcheck = _went_well")
        L.append("")
        names = ", ".join(p["name"] for p in fn["params"])
        made, given, kept, back = _py_given(fn, struct_by_type)
        # One call, with a session of its own if there is a gate.
        L.append(f"def {_py_name(logical)}({names}):")
        L += made
        if gate_enabled:
            L.append("    _sess = open_session()")
            L.append("    if _sess == 0:")
            L.append("        raise RuntimeError('open_session failed')")
            L.append("    try:")
            L.append(f"        _result = {raw_var}({', '.join([*given, '_sess'])})")
            L.append("    finally:")
            L.append("        close_session(_sess)")
        else:
            L.append(f"    _result = {raw_var}({', '.join(given)})")
        L += back
        if ret is not None:
            L.append("    return _result")
        L.append("")
        # Many calls: the lists are kept, and one session.
        L.append(f"def prealloc_{logical}({names}):")
        L += made
        L.append(f"    _pre = _PreallocCall({raw_var}, [{', '.join(given)}])")
        for name, var in kept:
            L.append(f"    _pre.{name} = {var}")
        L.append("    return _pre")
        L.append("")
    return "\n".join(L) + "\n"


def _gen_cs(fns, structs, exports, gate_info, abi_hash, dll_name, target="win64", takes_stops=True) -> str:
    fns, structs = _renamed(fns, structs, _cs_name)
    struct_by_type = {s["canonical"]: s for s in structs}
    gate_enabled = bool(gate_info.get("enabled"))
    stem = Path(dll_name).stem
    L: list[str] = []
    L.append("// Generated by kaelo build --bindgen — do not edit by hand.")
    L.append("using System;")
    L.append("using System.Runtime.CompilerServices;")
    L.append("using System.Runtime.InteropServices;")
    L.append("")
    L.append("namespace Kaelo.Generated")
    L.append("{")
    L += _cs_arrays(structs, struct_by_type)
    for s in structs:
        L.append("    [StructLayout(LayoutKind.Sequential)]")
        L.append(f"    public struct {s['name']}")
        L.append("    {")
        for fn, ft in s["fields"]:
            if ft == "bool":  # one byte: a bool field would make .NET copy the struct each time it goes to C
                byte = "_" + fn.lstrip("@")
                L.append(f"        private byte {byte}; public bool {fn} {{ get => {byte} != 0; set => {byte} = value ? (byte)1 : (byte)0; }}")
            else:
                L.append(f"        public {_cs_field_type(ft, struct_by_type)} {fn};")
        L.append("    }")
        L.append("")
    if takes_stops:
        L.append("    /// <summary>The Kaelo function stopped itself: its words say why and where. What it was changing may be half done.</summary>")
        L.append("    public sealed class KaeloException : Exception { public KaeloException(string why) : base(why) { } }")
        L.append("")
    L.append("    public static class Native")
    L.append("    {")
    L.append(f"        public const string ABI_HASH = \"{abi_hash}\";")
    L.append(f"        public const string TARGET = \"{target}\";")
    # .NET adds what a library is called on this system: fast.dll, libfast.so, fast.dylib.
    L.append(f"        public const string DLL = \"{stem}\";")
    L.append('        [DllImport(DLL, EntryPoint = "KaeloAbiHashV05", CallingConvention = CallingConvention.Cdecl)]')
    L.append("        private static extern IntPtr ReadAbiHash();")
    L.append("        static Native()")
    L.append("        {")
    L.append("            if (Marshal.PtrToStringAnsi(ReadAbiHash()) != ABI_HASH)")
    L.append('                throw new BadImageFormatException("Kaelo ABI mismatch: " + DLL);')
    if takes_stops:
        L.append("            KaeloTakeStops(1);")
    L.append("        }")
    if takes_stops:
        L.append("        [DllImport(DLL, CallingConvention = CallingConvention.Cdecl)]")
        L.append("        private static extern void KaeloTakeStops(int on);")
        L.append("        [DllImport(DLL, CallingConvention = CallingConvention.Cdecl)]")
        L.append("        private static extern IntPtr KaeloStopText();")
        L.append("        private static void WentWell()")
        L.append("        {")
        L.append("            IntPtr why = KaeloStopText();")
        L.append("            if (why != IntPtr.Zero) throw new KaeloException(Marshal.PtrToStringUTF8(why));")
        L.append("        }")
    L.append(f"        public const bool GateEnabled = {'true' if gate_enabled else 'false'};")
    L.append(f"        public const ulong HandshakeKey = {int(gate_info.get('handshake_key', 0)) if gate_enabled else 0}UL;")
    L.append(f"        public const ulong OpenChallenge = {int(gate_info.get('challenge', 0)) if gate_enabled else 0}UL;")
    for k, v in exports.items():
        L.append(f"        public const string Export_{k} = \"{v}\";")
    L.append("")
    if gate_enabled:
        L.append(f"        [DllImport(DLL, EntryPoint = \"{gate_info['open_session']}\", CallingConvention = CallingConvention.Cdecl)]")
        L.append("        private static extern ulong Raw_open_session(ulong challenge);")
        L.append(f"        [DllImport(DLL, EntryPoint = \"{gate_info['close_session']}\", CallingConvention = CallingConvention.Cdecl)]")
        L.append("        private static extern int Raw_close_session(ulong handle);")
        L.append("")
    for fn in fns:
        logical = fn["logical"]
        ret = fn["ret"]
        cs_ret = "void" if ret is None else _cs_field_type(ret, struct_by_type)
        plain = {"bool": "byte"}  # what C sees
        raw_params = []
        pub_params = []
        for idx_p, p in enumerate(fn["params"]):
            kind, base, inner = _param_type_name(p["type"], struct_by_type, cs=True)
            if kind == "slice":
                ro = p["mode"] != "inout"
                pub_params.append(f"{'ReadOnlySpan' if ro else 'Span'}<{inner}> {p['name']}")
                raw_params.extend([f"ref {plain.get(inner, inner)} a{idx_p}_ptr", f"long a{idx_p}_len"])
            elif kind == "callback":
                ptypes, cret = inner
                dname = f"Callback_{logical}_{idx_p}"
                dret = "void" if cret == "void" else _cs_field_type(cret, struct_by_type)
                one_byte = "MarshalAs(UnmanagedType.U1)]"
                dargs = ", ".join(f"{f'[{one_byte} ' * (pt == 'bool')}{_cs_field_type(pt, struct_by_type)} a{k}" for k, pt in enumerate(ptypes))
                if cret == "bool":
                    L.append(f"        [return: {one_byte}")
                L.append("        [UnmanagedFunctionPointer(CallingConvention.Cdecl)]")
                L.append(f"        public delegate {dret} {dname}({dargs});")
                pub_params.append(f"{dname} {p['name']}")
                raw_params.append(f"{dname} {p['name']}")
            elif kind == "scalar" and p["mode"] == "inout":
                pub_params.append(f"ref {inner} {p['name']}")
                raw_params.append(f"ref {plain.get(inner, inner)} {p['name']}")
            else:
                pub_params.append(f"{inner} {p['name']}")
                raw_params.append(f"{plain.get(inner, inner)} {p['name']}")
        if gate_enabled:
            raw_params.append("ulong session")
        L.append(f"        [DllImport(DLL, EntryPoint = \"{exports[logical]}\", CallingConvention = CallingConvention.Cdecl)]")
        L.append(f"        private static extern {plain.get(cs_ret, cs_ret)} Raw_{logical}({', '.join(raw_params)});")
        L.append("")
        L.append(f"        public static {cs_ret} {_cs_name(logical)}({', '.join(pub_params)})")
        L.append("        {")
        call_args = []
        for p in fn["params"]:
            kind, base, inner = _param_type_name(p["type"], struct_by_type, cs=True)
            if kind == "slice":
                seen = f"MemoryMarshal.Cast<bool, byte>({p['name']})" if inner == "bool" else p["name"]
                call_args.extend([f"ref MemoryMarshal.GetReference({seen})", f"{p['name']}.Length"])
            elif kind == "scalar" and p["mode"] == "inout":
                call_args.append(f"ref Unsafe.As<bool, byte>(ref {p['name']})" if inner == "bool" else f"ref {p['name']}")
            elif inner == "bool":
                call_args.append(f"{p['name']} ? (byte)1 : (byte)0")
            else:
                call_args.append(p["name"])
        if gate_enabled:
            L.append("            ulong session = Raw_open_session(OpenChallenge);")
            L.append("            if (session == 0UL)")
            L.append("                throw new InvalidOperationException(\"open_session failed\");")
            L.append("            try")
            L.append("            {")
            call = f"Raw_{logical}({', '.join(call_args + ['session'])})" + " != 0" * (ret == "bool")
            L += _cs_call(call, ret, takes_stops, "                ")
            L.append("            }")
            L.append("            finally")
            L.append("            {")
            L.append("                if (session != 0UL) Raw_close_session(session);")
            L.append("            }")
        else:
            call = f"Raw_{logical}({', '.join(call_args)})" + " != 0" * (ret == "bool")
            L += _cs_call(call, ret, takes_stops, "            ")
        L.append("        }")
        L.append("")
    L.append("    }")
    L.append("}")
    return "\n".join(L) + "\n"


def _binding_schema(typed, gate_info):
    fns = _export_functions(typed)
    structs = _boundary_structs(typed, fns)
    exports = {}
    for fn in fns:
        key = fn["canonical"]
        if gate_info.get("enabled") and key in (gate_info.get("exports") or {}):
            exports[fn["logical"]] = gate_info["exports"][key]
        else:
            exports[fn["logical"]] = f"kaelo_{fn['canonical']}"
    abi_hash = _abi_hash(fns, structs, gate_info, exports)
    return fns, structs, exports, abi_hash


def abi_metadata_ir(typed, gate_info, config=None):
    """Expose a read-only compatibility identifier for paired wrappers."""
    cfg = config or typed.build
    digest = _binding_schema(typed, gate_info)[-1]
    return (f'\n@.binding_abi = private constant [65 x i8] c"{digest}\\00"\n'
            f'define {public(cfg.target)}ptr @KaeloAbiHashV05() {{\n'
            '  ret ptr @.binding_abi\n}\n') + (
            f'define {public(cfg.target)}void @KaeloTakeStops(i32 %on) {{\n  call void @kaelort_take_stops(i32 %on)\n  ret void\n}}\n'
            f'define {public(cfg.target)}ptr @KaeloStopText() {{\n  %text = call ptr @kaelort_stop_text()\n  ret ptr %text\n}}\n' if cfg.takes_stops else "")


def generate_bindings(typed, out_base, dll_name: str, langs, gate_info=None, target: str = "win64", takes_stops: bool | None = None):
    stops = typed.build.takes_stops if takes_stops is None else takes_stops
    gate_info = gate_info or {"enabled": False}
    langs = [x.strip().lower() for x in langs if x.strip()]
    fns, structs, exports, abi_hash = _binding_schema(typed, gate_info)
    out_base = Path(out_base)
    files = {}
    if "py" in langs:
        py_path = Path(str(out_base) + "_g.py")
        py_path.write_text(_gen_python(fns, structs, exports, gate_info,
                                       abi_hash, dll_name, target=target, takes_stops=stops), encoding="utf-8", newline="\n")
        files["py"] = str(py_path)
    if "cs" in langs:
        cs_path = Path(str(out_base) + ".g.cs")
        cs_path.write_text(_gen_cs(fns, structs, exports, gate_info,
                                   abi_hash, dll_name, target=target, takes_stops=stops), encoding="utf-8", newline="\n")
        files["cs"] = str(cs_path)
    return {
        "langs": langs,
        "files": files,
        "abi_hash": abi_hash,
        "exports": exports,
        "gate_enabled": bool(gate_info.get("enabled")),
        "target": target,
        "functions": [fn["logical"] for fn in fns],
        "structs": [s["name"] for s in structs],
    }
