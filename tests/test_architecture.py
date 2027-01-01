"""What ARCHITECTURE.md says about the source is true: who may use whom, and which file does what."""
import ast
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAY_USE = {
    "core": (),
    "syntax": ("core",),
    "sema": ("core", "syntax"),
    "mir": ("core", "syntax", "sema"),
    "runtime": ("core",),
    "interp": ("core", "syntax", "sema"),
    "codegen": ("core", "syntax", "sema", "runtime", "mir"),
    "extensions": ("core", "syntax", "sema", "codegen"),
    "tools": ("core", "syntax", "sema", "runtime", "interp", "codegen", "extensions", "mir"),
    "python": (),
}


def sources(*folders):
    return [f for folder in folders for f in sorted((ROOT / folder).rglob("*.py"))]


def imports(tree):
    """(the line, the module, the names it takes, does it stand at the top of the file?)"""
    top = set(map(id, tree.body))
    for x in ast.walk(tree):
        if isinstance(x, ast.ImportFrom) and not x.level:
            yield x.lineno, x.module, [a.asname or a.name for a in x.names], id(x) in top
        elif isinstance(x, ast.Import):
            for a in x.names:
                yield x.lineno, a.name, [(a.asname or a.name).split(".")[0]], id(x) in top


def _reach(graph, start):
    seen, stack = set(), [start]
    while stack:
        cur = stack.pop()
        if cur not in seen:
            seen.add(cur)
            stack.extend(graph[cur] - seen)
    return seen


class Architecture(unittest.TestCase):
    def test_layers(self):
        for folder, others in MAY_USE.items():
            for file in sources(folder):
                for line, module, _, _ in imports(ast.parse(file.read_text(encoding="utf-8"))):
                    layer = module.split(".")[0]
                    if layer in MAY_USE and layer != folder:
                        self.assertIn(layer, others, f"{file.relative_to(ROOT)}:{line}: {folder}/ must not use {layer}/")

    def test_the_core_knows_no_extension(self):
        names = [f.parent.name for f in (ROOT / "extensions").glob("*/plugin.py")]
        self.assertGreaterEqual(len(names), 2)
        for file in sources("core", "syntax", "sema", "mir", "interp", "codegen", "tools"):
            text = file.read_text(encoding="utf-8")
            for name in names:
                self.assertNotIn(name, text, f"{file.relative_to(ROOT)} names the extension {name}")

    def test_extensions_bring_their_own_attributes(self):
        """An attribute that an extension registers is not also allowed by sema on its own (a plugin removed would take it away)."""
        from extensions.registry import CORE_FUNC_ATTRS, CORE_STRUCT_ATTRS, build_default_registry
        from sema.common import ALLOWED_ATTRIBUTES, ALLOWED_STRUCT_ATTRIBUTES
        registry = build_default_registry()
        brought = {a for e in registry.list_extensions() for a in e.attributes}
        self.assertEqual((set(CORE_FUNC_ATTRS), set(CORE_STRUCT_ATTRS)), (set(ALLOWED_ATTRIBUTES), set(ALLOWED_STRUCT_ATTRIBUTES)))
        self.assertEqual(set(), brought & (set(ALLOWED_ATTRIBUTES) | set(ALLOWED_STRUCT_ATTRIBUTES)))

    def test_attribute_semantics_are_extension_owned(self):
        """F-003: sema/prover/codegen read typed flags, not attribute names owned by @test/@gpu."""
        from extensions.registry import build_default_registry
        for rel in ("sema/types/decls.py", "tools/prove.py", "codegen/stay.py"):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn('attr.name == "test"', text, rel)
            self.assertNotIn('a.name == "gpu"', text, rel)
        registry = build_default_registry()
        policy = registry.attribute_policy()
        self.assertEqual({"gpu", "math_opaque"}, set(policy.flags["gpu"]))
        self.assertIn("test", policy.validators)
        self.assertFalse(hasattr(registry, "validate_attributes"), "attribute validation must have one authority")
        self.assertFalse(hasattr(registry, "validate_semantics"), "attribute validation must have one authority")
        sema_text = (ROOT / "sema").rglob("*.py")
        self.assertFalse(any("extra_attributes" in f.read_text(encoding="utf-8") for f in sema_text))
        test_ext = next(e for e in registry.list_extensions() if e.name == "test")
        self.assertIsNotNone(test_ext.validate_attribute)

    def test_struct_attributes_follow_attribute_policy(self):
        """Extension attributes declared in AttributePolicy are allowed on structs; unknown struct attrs use E105."""
        from sema import check_program
        from sema.common import AttributePolicy
        from syntax.parser import parse_source
        policy = AttributePolicy(names=frozenset({"tag"}))
        typed, wrong = check_program(parse_source("@tag\nstruct S { x: int }\nfn main() {}\n", "attrs.klo"), attribute_policy=policy)
        self.assertEqual([], [d.message for d in wrong])
        self.assertIsNotNone(typed)
        typed, wrong = check_program(parse_source("@nope\nstruct S { x: int }\nfn main() {}\n", "attrs2.klo"), attribute_policy=policy)
        self.assertIsNone(typed)
        self.assertEqual(["E105_UNKNOWN_ATTRIBUTE"], [d.code for d in wrong])

    def test_checking_needs_neither_interpreter_nor_llvm(self):
        """Nor does it load them: an editor and an AI ask all the time."""
        seen, todo = set(), ["tools.cli", "tools.front"]
        while todo:
            name = todo.pop()
            file = next((f for f in (ROOT / (name.replace(".", "/") + ".py"), ROOT / name.replace(".", "/") / "__init__.py") if f.is_file()), None)
            if name in seen or file is None:
                continue
            seen.add(name)
            for _, module, names, top in imports(ast.parse(file.read_text(encoding="utf-8"))):
                if top:
                    todo += [module, *(f"{module}.{n}" for n in names)]
        self.assertFalse([n for n in seen if n.split(".")[0] in ("interp", "codegen", "runtime", "mir")])

    def test_mir_ir_import_is_light(self):
        """Codegen may read MIR data structures without importing lowering/interpreter/verifier."""
        import subprocess
        import sys
        code = ("import sys, mir.ir; heavy = {'mir.lower', 'mir.interpret', 'mir.builtins', "
                "'mir.collections', 'mir.verify', 'mir.aggregates'}; "
                "assert not (heavy & set(sys.modules)), sorted(heavy & set(sys.modules))")
        done = subprocess.run([sys.executable, "-B", "-c", code], cwd=str(ROOT),
                              capture_output=True, text=True, timeout=30)
        self.assertEqual(0, done.returncode, done.stderr)
        self.assertEqual({"core", "syntax", "sema", "runtime", "mir"}, set(MAY_USE["codegen"]))

    def test_nothing_is_imported_in_vain(self):
        for file in sources(*MAY_USE, "tests", "bench", "editors"):
            if file.name == "__init__.py":
                continue
            tree = ast.parse(file.read_text(encoding="utf-8"))
            used = {x.id for x in ast.walk(tree) if isinstance(x, ast.Name)}
            used |= {word for x in ast.walk(tree) if isinstance(x, ast.Constant) and isinstance(x.value, str) for word in re.findall(r"\w+", x.value)}  # types in quotes
            for line, module, names, top in imports(tree):
                if top and module != "__future__":
                    self.assertFalse(set(names) - used, f"{file.relative_to(ROOT)}:{line}: nobody uses this")

    def test_tools_has_no_import_cycles(self):
        """`tools/` forms an acyclic import graph, including function-local imports."""
        tool_mods = {f"tools.{f.stem}" for f in sources("tools") if f.name != "__init__.py"}
        graph = {m: set() for m in tool_mods}
        for file in sources("tools"):
            if file.name == "__init__.py":
                continue
            src = f"tools.{file.stem}"
            for _, module, names, _ in imports(ast.parse(file.read_text(encoding="utf-8"))):
                for target in (module, *(f"{module}.{n}" for n in names)):
                    if target in tool_mods and target != src:
                        graph[src].add(target)
        cl = {m: _reach(graph, m) for m in tool_mods}
        cycles = sorted({tuple(sorted(d for d in vs if m in cl[d])) for m, vs in cl.items() if len([d for d in vs if m in cl[d]]) > 1})
        self.assertEqual(cycles, [], f"import cycle in tools/: {cycles}")

    def test_no_top_level_import_cycles(self):
        """Top-level imports across all compiler layers form a DAG."""
        mods = {}
        for folder in MAY_USE:
            for file in sources(folder):
                rel = file.relative_to(ROOT).with_suffix("")
                key = ".".join(rel.parts).removesuffix(".__init__")
                mods[key] = file
        graph = {m: set() for m in mods}
        for key, file in mods.items():
            tree = ast.parse(file.read_text(encoding="utf-8"))
            for node in tree.body:
                if isinstance(node, ast.Import):
                    deps = [a.name for a in node.names]
                elif isinstance(node, ast.ImportFrom):
                    base = (key if file.name == "__init__.py" else key.rpartition(".")[0]).split(".")
                    src = ".".join(base[:len(base) + 1 - node.level] + ([node.module] if node.module else [])) if node.level else node.module
                    deps = ([src] if node.module else []) + [f"{src}.{a.name}" for a in node.names if src]
                else:
                    continue
                for target in deps:
                    if target in mods and target != key:
                        graph[key].add(target)

        cl = {m: _reach(graph, m) for m in mods}
        cycles = sorted({tuple(sorted(d for d in vs if m in cl[d])) for m, vs in cl.items() if len([d for d in vs if m in cl[d]]) > 1})
        self.assertEqual(cycles, [], f"top-level import cycle: {cycles}")

    def test_typed_program_has_no_build_or_codegen_state(self):
        """Build options live on frozen BuildConfig and codegen outputs on CodegenResult; TypedProgram stays read-only input."""
        from dataclasses import FrozenInstanceError, fields
        from core.codegen_result import CodegenResult
        from core.config import BuildConfig, ContractPlan
        from sema.common import TypedFunction, TypedProgram
        cfg = BuildConfig()
        with self.assertRaises(FrozenInstanceError):
            cfg.target = "linux-x64"
        tp_fields = {f.name for f in fields(TypedProgram)}
        removed_build = {
            "target", "cpu", "profile", "checked", "debug_traps", "takes_stops",
            "emit_exe", "emit_test_runner", "lto", "sanitize", "heap_stats",
            "check_entry_contracts", "keep_contracts", "clang_flags", "gpu",
        }
        self.assertEqual(set(), tp_fields & removed_build)
        self.assertIn("build", tp_fields)
        self.assertEqual(set(), {"kept", "kept_requires"} & {f.name for f in fields(TypedFunction)})
        self.assertFalse(hasattr(TypedFunction, "promised"))
        self.assertFalse(hasattr(TypedProgram, "checked_requires"))
        plan = ContractPlan()
        with self.assertRaises(TypeError):
            plan.kept["x"] = (0,)
        outputs = {"card", "runtime_object", "outlined", "debug_info", "glue", "literals", "constant_lists", "symbol_uses"}
        self.assertEqual(set(), tp_fields & outputs)
        self.assertTrue(outputs <= {f.name for f in fields(CodegenResult)})
        src = (ROOT / "codegen" / "module.py").read_text(encoding="utf-8")
        for name in outputs:
            self.assertNotIn(f"typed.{name}", src)
        self.assertNotIn("builtin_calls.pop", (ROOT / "codegen" / "expressions.py").read_text(encoding="utf-8"))
        self.assertNotIn('bi["view"] =', (ROOT / "interp" / "builtins.py").read_text(encoding="utf-8"))

        # Runtime snapshot: interpreter caches and codegen plain scopes must not write sema data.
        import sys
        from collections.abc import Mapping
        if __package__:
            from .cases import check
        else:
            from cases import check
        from codegen import generate
        from interp.machine import Interpreter

        def plain(value):
            if isinstance(value, Mapping):
                return {k: plain(v) for k, v in value.items()}
            if isinstance(value, (list, tuple)):
                return tuple(plain(v) for v in value)
            if isinstance(value, (set, frozenset)):
                return frozenset(plain(v) for v in value)
            return value

        def snapshot(typed):
            return {
                name: (plain(tf.builtin_calls), plain(tf.expr_types), plain(tf.decl_types),
                       plain(tf.resolved), plain(tf.given_away))
                for name, tf in typed.functions.items()
            }

        # The checked program itself is sealed read-only, including nested metadata containers.
        const_source = "const P: Slice[int] = [2, 3, 5, 7]\nfn t0() -> int { P.sum() }"
        typed, errors = check(const_source)
        self.assertEqual([], [d.message for d in errors])
        self.assertTrue(typed._sealed and typed.functions["t0"]._sealed)
        with self.assertRaises(AttributeError):
            typed.functions["t0"].is_pub = True
        with self.assertRaises(TypeError):
            typed.functions["t0"].expr_types[0] = "String"
        with self.assertRaises(TypeError):
            typed.functions["t0"].builtin_calls[0] = {}
        with self.assertRaises(AttributeError):
            typed.functions["t0"].given_away.add(0)
        with self.assertRaises(TypeError):
            typed.functions["new"] = typed.functions["t0"]
        with self.assertRaises(AttributeError):
            typed.owning_structs.add("X")

        before = snapshot(typed)
        self.assertEqual(17, Interpreter(typed).call_function("t0", []))
        self.assertEqual(before, snapshot(typed))

        copy_source = 'fn f(s: str) -> str { let m = {"a": "b"}\n m[s] }'
        typed, errors = check(copy_source)
        self.assertEqual([], [d.message for d in errors])
        self.assertTrue(any(b.get("kind") == "lib_copy" for tf in typed.functions.values() for b in tf.builtin_calls.values()))
        before = snapshot(typed)
        target = "win64" if sys.platform == "win32" else "linux64"
        ir, errors, _ = generate(typed, BuildConfig(target=target, profile="release", clang_flags=()))
        self.assertTrue(ir)
        self.assertEqual([], [d.message for d in errors])
        self.assertEqual(before, snapshot(typed))

        # Contract planning is per-build session data; it must not write back onto TypedFunction.
        from tools.compile import plan_contracts
        contract_source = ("fn need(n: int) -> int require n > 0 { n }\n"
                           "fn work() -> int ensure result > 0 { need(1) }\n"
                           "fn main() { print(work()) }\n")
        typed, errors = check(contract_source)
        self.assertEqual([], [d.message for d in errors])
        before = snapshot(typed)
        cfg = BuildConfig(target=target, profile="release", keep_contracts=True, clang_flags=())
        plan, doubts, calls = plan_contracts(typed, "exe", fast=True, keep_ensure=True, config=cfg)
        self.assertIsInstance(plan, ContractPlan)
        tf = typed.functions["work"]
        self.assertTrue(plan.promised(tf, "release"))
        self.assertEqual(before, snapshot(typed))

    def test_sealed_hole_and_required_plan(self):
        from codegen import generate
        from core.config import BuildConfig
        from sema import check_program
        from syntax.parser import parse_source

        typed, errors = check_program(parse_source("fn f(a: int) -> int { ??? }", "draft.klo"))
        self.assertEqual([], [d.message for d in errors])
        hole = next(iter(typed.functions["f"].holes.values()))
        self.assertEqual(["a"], hole.to_dict(typed)["fits"])
        with self.assertRaises(AttributeError):
            hole.names.clear()
        with self.assertRaises(AttributeError):
            hole.wants = "bool"

        typed, errors = check_program(parse_source("fn main() require false {}", "main.klo"))
        self.assertEqual([], [d.message for d in errors])
        with self.assertRaisesRegex(ValueError, "contract_plan"):
            generate(typed, BuildConfig(keep_contracts=True))

    def test_builtin_ops_contract(self):
        """BUILTIN_OPS is the single inventory, dispatch table source, and semantic metadata source for builtins."""
        from codegen.builtins import CODEGEN_BUILTIN_OPS, lower_builtin, lower_slice_builtin
        from codegen.library import CODEGEN_OPS
        from core.ops import BUILTIN_OPS, MUTATING_KINDS
        from interp.builtins import INTERP_BUILTIN_OPS, eval_builtin
        from interp.library import INTERP_OPS
        from sema.facts.effects import OF_KIND, SHARED
        from sema.names.library import APIS
        from sema.owners.keeps import GIVEN, TAKEN
        api_kinds = {entry[3] for entry in APIS.values()}
        self.assertEqual(set(CODEGEN_OPS), api_kinds)
        self.assertEqual(set(INTERP_OPS), api_kinds)
        for kind in api_kinds:
            self.assertIn(f"lib_{kind}", BUILTIN_OPS)
        for kind in MUTATING_KINDS:
            self.assertIn(kind, BUILTIN_OPS)
            self.assertTrue(BUILTIN_OPS[kind].mutates_receiver)
        literal_kinds = set()
        for file in sources("sema"):
            text = file.read_text(encoding="utf-8")
            for m in re.finditer(r'builtin_calls\[[^\]]+\]\s*=\s*(?:\{|dict\()(.*?)(?:\}|\))', text, re.S):
                for kind in re.findall(r'"kind"\s*:\s*"([a-z0-9_]+)"', m.group(1)):
                    if not kind.endswith("_"):
                        literal_kinds.add(kind)
        self.assertEqual([], sorted(literal_kinds - set(BUILTIN_OPS)), "sema emits builtin kinds missing from core/ops.py")
        self.assertEqual(set(BUILTIN_OPS), set(CODEGEN_BUILTIN_OPS))
        self.assertEqual(set(BUILTIN_OPS), set(INTERP_BUILTIN_OPS))
        for table in (CODEGEN_BUILTIN_OPS, INTERP_BUILTIN_OPS):
            for kind, handler in table.items():
                self.assertTrue(callable(handler), f"handler for {kind} is not callable")
        self.assertTrue(callable(lower_builtin) and callable(lower_slice_builtin) and callable(eval_builtin))
        expr = (ROOT / "codegen" / "expressions.py").read_text(encoding="utf-8")
        self.assertIn("lower_builtin(self, e, lib, typ)", expr)
        self.assertIn("lower_slice_builtin(self, e,", expr)
        for forbidden in ("from codegen.library import lower", "_lower_builtin_call", "_lower_builtin_method"):
            self.assertNotIn(forbidden, expr)
        machine = (ROOT / "interp" / "machine.py").read_text(encoding="utf-8")
        self.assertIn("eval_builtin(self, e, tf, env, call)", machine)
        self.assertIn('INTERP_BUILTIN_OPS["map_slot"]', machine)
        self.assertNotIn("evaluate_library", machine)
        self.assertEqual({"lib_" + kind: effect for effect, _p, _r, kind in APIS.values() if effect}, OF_KIND)
        self.assertEqual({kind for kind, spec in BUILTIN_OPS.items() if spec.category == "shared"}, set(SHARED))
        self.assertEqual({kind for kind, spec in BUILTIN_OPS.items() if spec.may_keep_operands}, set(GIVEN))
        self.assertEqual({kind for kind, spec in BUILTIN_OPS.items() if spec.may_consume_receiver}, set(TAKEN))
        self.assertEqual({
            "vec_push", "vec_resize", "array_of", "array_fill", "lib_insert", "lib_set_insert",
            "lib_chan_send", "lib_unwrap_or", "lib_box", "lib_box_into_raw", "lib_mutex_new", "lib_try",
        }, set(GIVEN))
        self.assertEqual({"lib_into_inner", "lib_unwrap_or"}, set(TAKEN))
        # MIR ownership roles are declared once in core.ops and cover every MIR Builtin kind.
        from core.ops import (
            BUILTIN_RULES, MIR_INTERNAL_OPS, MIR_ROLE_TOKENS, mir_move_operands, mir_required_moved, mir_spec,
        )
        from mir.builtins import SUPPORTED_KINDS, _CUSTOM_CHECKS
        self.assertEqual(set(BUILTIN_RULES), set(SUPPORTED_KINDS))
        for rule in BUILTIN_RULES.values():
            self.assertTrue(not rule.check or rule.check in _CUSTOM_CHECKS, rule)
        self.assertEqual(set(), set(MIR_INTERNAL_OPS) & set(BUILTIN_OPS))
        for kind in SUPPORTED_KINDS:
            self.assertIsNotNone(mir_spec(kind), f"MIR builtin {kind} has no OpSpec/MIR_INTERNAL_OPS entry")
        self.assertEqual(set(SUPPORTED_KINDS),
                         (set(BUILTIN_OPS) & set(SUPPORTED_KINDS)) | set(MIR_INTERNAL_OPS))
        for kind, spec in (*BUILTIN_OPS.items(), *MIR_INTERNAL_OPS.items()):
            if spec.mir_roles:
                self.assertTrue(set(spec.mir_roles) <= MIR_ROLE_TOKENS or spec.mir_roles == ("move*",), kind)
        self.assertEqual(("receiver", "move"), BUILTIN_OPS["vec_push"].mir_roles)
        self.assertEqual([1], mir_move_operands("vec_push", 2))
        self.assertEqual((1,), mir_required_moved("vec_push", (False, True)))
        self.assertEqual((), mir_required_moved("vec_push", (False, False)))
        self.assertEqual([1, 2], mir_move_operands("lib_insert", 3))
        self.assertEqual([0, 1], mir_move_operands("array_of", 2))
        self.assertEqual((0, 1), mir_required_moved("array_of", (True, True)))
        self.assertEqual((), mir_required_moved("__box_share", (True,)))

    def test_proof_walk_phase_state_is_explicit(self):
        """Proof phase state lives in WalkPhase/FloatFacts and is switched only through phase_scope."""
        from dataclasses import fields
        from tools.proof.phase import FloatFacts, Pointwise1D, Pointwise2D, PointwiseStrided, ReductionTarget, WalkPhase
        phase_names = {f.name for f in fields(WalkPhase)}
        self.assertTrue({"pointwise", "reduction", "active_reds", "contract", "computed", "at_one", "fuel_hit"} <= phase_names)
        self.assertTrue({"preds", "diffs"} <= {f.name for f in fields(FloatFacts)})
        for cls in (Pointwise1D, PointwiseStrided, Pointwise2D, ReductionTarget):
            self.assertTrue(fields(cls))
        legacy = ("_pw_target", "_red_target", "_active_reds", "f_preds", "f_diff", "_in_computed",
                  "at_one", "fuel_hit", "contract")
        for rel in ("tools/proof/engine.py", "tools/proof/float.py", "tools/loops.py"):
            text = (ROOT / rel).read_text(encoding="utf-8")
            for name in legacy:
                self.assertNotIn(f"self.{name}", text, f"{rel} still uses implicit walk state self.{name}")
        self.assertIn("self.phase = WalkPhase()", (ROOT / "tools/proof/engine.py").read_text(encoding="utf-8"))
        self.assertIn("self.float_facts = FloatFacts()", (ROOT / "tools/proof/engine.py").read_text(encoding="utf-8"))
        # The scope restores nested fields even when an inner scope exits.
        from tools.proof.engine import _Walk
        walk = object.__new__(_Walk)
        walk.phase = WalkPhase()
        with walk.phase_scope(at_one=True, contract="shown"):
            self.assertTrue(walk.phase.at_one)
            self.assertEqual("shown", walk.phase.contract)
            with walk.phase_scope(contract="trusted", fuel_hit=True):
                self.assertEqual("trusted", walk.phase.contract)
                self.assertTrue(walk.phase.fuel_hit)
            self.assertEqual("shown", walk.phase.contract)
            self.assertFalse(walk.phase.fuel_hit)
            self.assertTrue(walk.phase.at_one)
        self.assertFalse(walk.phase.at_one)
        self.assertIsNone(walk.phase.contract)
        with self.assertRaises(TypeError):
            with walk.phase_scope(not_a_phase_field=True):
                pass

    def test_checker_mixin_coupling_does_not_grow(self):
        """Checker mixins stay inside the recorded cross-call budget while consolidation removes them."""
        checker = (ROOT / "sema" / "types" / "checker.py").read_text(encoding="utf-8")
        imported = [n for n in re.findall(r"from [\w.]+ import (\w+)", checker) if n != "annotations"]
        classes = {}
        for file in sources("sema"):
            for node in ast.parse(file.read_text(encoding="utf-8")).body:
                if isinstance(node, ast.ClassDef) and node.name in imported:
                    classes[node.name] = node
        owners, methods = {}, 0
        for name, cls in classes.items():
            for fn in cls.body:
                if isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    owners.setdefault(fn.name, set()).add(name)
                    methods += 1
        edges, refs = set(), 0
        for name, cls in classes.items():
            for fn in cls.body:
                if not isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    continue
                for node in ast.walk(fn):
                    if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "self":
                        for target in owners.get(node.attr, set()) - {name}:
                            edges.add((name, target))
                            refs += 1
        self.assertLessEqual(len(classes), 19)
        self.assertLessEqual(len(edges), 124, f"checker mixins gained cross-class calls: {sorted(edges)}")
        self.assertLessEqual(refs, 1659)
        self.assertLessEqual(methods, 353)

    def test_mir_handler_tables_cover_every_instruction_and_builtin(self):
        """Verifier, interpreter and builtin executor keep an explicit handler for every MIR kind."""
        from mir import builtins, interpret, ir, verify
        instructions = {
            ir.Const, ir.Copy, ir.Alias, ir.Binary, ir.Unary, ir.Compare, ir.Cast, ir.Call, ir.Intrinsic,
            ir.Move, ir.Drop, ir.Forget, ir.MakeStruct, ir.MakeEnum, ir.MakeTuple, ir.GetField, ir.GetTuple,
            ir.EnumTest, ir.GetVariantField, ir.ReleaseVariant, ir.TextLength, ir.TextEqual, ir.TextConvert,
            ir.Builtin, ir.FnRef, ir.Invoke,
        }
        self.assertEqual(instructions, set(verify._HANDLERS))
        self.assertEqual(instructions, set(interpret._RUN_HANDLERS) | set(interpret._RUN_INLINE))
        self.assertFalse(set(interpret._RUN_HANDLERS) & set(interpret._RUN_INLINE))
        self.assertEqual(set(builtins.SUPPORTED_KINDS), set(builtins._EXEC_HANDLERS))
        for rule in builtins.BUILTIN_RULES.values():
            self.assertTrue(not rule.check or rule.check in builtins._CUSTOM_CHECKS, rule)

    def test_the_map_is_complete(self):
        text = (ROOT / "ARCHITECTURE.md").read_text(encoding="utf-8")
        there = {f.name for f in ROOT.rglob("*") if f.is_file() and ".kaelo-cache" not in f.parts and ".git" not in f.parts}
        named = set(re.findall(r"`(?:[\w/]+/)?(\w+\.(?:py|c|cpp|klo|js|json|md))`", text))
        self.assertFalse(named - there, "ARCHITECTURE.md names files that are not there")
        ours = {f.name for f in (*sources("core", "syntax", "sema", "mir", "interp", "codegen", "tools"), *(ROOT / "runtime").glob("*.c*"), *(ROOT / "std").glob("*.klo"))} - {"__init__.py"}
        self.assertFalse(ours - named, "ARCHITECTURE.md does not say what these are for")


class LocalImpact(unittest.TestCase):
    def test_changed_sources_select_the_tests_that_cover_them(self):
        from tests import local
        expected = {
            "mir/bounds_proof.py": {"test_decisions", "test_mir_pilot", "test_mir"},
            "sema/forms/arguments.py": {"test_audit_syntax"},
            "core/decisions.py": {"test_decisions"},
            "sema/types/contracts.py": {"test_tools.Commands.test_contract_hash_covers_referenced_entities",
                                        "test_tools.Commands.test_contract_hash_tracks_generic_function_called_indirectly"},
            "tests/test_audit_syntax.py": {"test_audit_syntax"},
        }
        for path, wanted in expected.items():
            areas, _, _ = local.map_changes([path])
            self.assertTrue(areas, path)
            tests = {selector for area in areas for selector in local.AREAS[area].get("tests", ())}
            self.assertLessEqual(wanted, tests, path)

    def test_a_changed_sample_runs_its_cases_without_an_area(self):
        from tests import local
        real_changed, real_run = local.git_changed, local.run_local
        calls = []
        local.git_changed = lambda base: ["tests/samples/generic_methods.klo"]
        local.run_local = lambda areas, **kwargs: calls.append((areas, kwargs)) or 0
        try:
            self.assertEqual(0, local.main(["--changed"]))
        finally:
            local.git_changed, local.run_local = real_changed, real_run
        self.assertEqual(1, len(calls))
        areas, kwargs = calls[0]
        self.assertEqual(([], ["generic_methods"], []), (areas, kwargs["extra_cases"], kwargs["extra_programs"]))


if __name__ == "__main__":
    unittest.main()
