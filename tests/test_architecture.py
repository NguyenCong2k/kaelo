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
    "codegen": ("core", "syntax", "sema", "runtime"),
    "extensions": ("core", "syntax", "sema", "codegen"),
    "tools": ("core", "syntax", "sema", "runtime", "interp", "codegen", "extensions"),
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
        self.assertFalse([n for n in seen if n.split(".")[0] in ("interp", "codegen", "runtime")])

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
        def reach(start):
            seen, stack = set(), [start]
            while stack:
                cur = stack.pop()
                if cur not in seen:
                    seen.add(cur)
                    stack.extend(graph[cur] - seen)
            return seen
        cl = {m: reach(m) for m in tool_mods}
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

        def reach(start):
            seen, stack = set(), [start]
            while stack:
                cur = stack.pop()
                if cur not in seen:
                    seen.add(cur)
                    stack.extend(graph[cur] - seen)
            return seen

        cl = {m: reach(m) for m in mods}
        cycles = sorted({tuple(sorted(d for d in vs if m in cl[d])) for m, vs in cl.items() if len([d for d in vs if m in cl[d]]) > 1})
        self.assertEqual(cycles, [], f"top-level import cycle: {cycles}")

    def test_build_config_is_frozen_and_separate(self):
        """Build options live on frozen BuildConfig, not as flat mutable fields on TypedProgram."""
        from dataclasses import FrozenInstanceError, fields
        from core.config import BuildConfig
        from sema.common import TypedProgram
        cfg = BuildConfig()
        with self.assertRaises(FrozenInstanceError):
            cfg.target = "linux-x64"
        removed = {
            "target", "cpu", "profile", "checked", "debug_traps", "takes_stops",
            "emit_exe", "emit_test_runner", "lto", "sanitize", "heap_stats",
            "check_entry_contracts", "keep_contracts", "clang_flags", "gpu",
        }
        tp_fields = {f.name for f in fields(TypedProgram)}
        self.assertEqual(set(), tp_fields & removed)
        self.assertIn("build", tp_fields)

    def test_codegen_result_separate_from_typed_program(self):
        """Codegen outputs live in CodegenResult; TypedProgram is read-only input after sema."""
        from dataclasses import fields
        from core.codegen_result import CodegenResult
        from sema.common import TypedProgram
        tp_fields = {f.name for f in fields(TypedProgram)}
        result_fields = {f.name for f in fields(CodegenResult)}
        outputs = {"card", "runtime_object", "outlined", "debug_info", "glue", "literals", "constant_lists", "symbol_uses"}
        self.assertEqual(set(), tp_fields & outputs)
        self.assertTrue(outputs <= result_fields)
        # Generation must not write these attributes back onto TypedProgram.
        src = (ROOT / "codegen" / "module.py").read_text(encoding="utf-8")
        for name in outputs:
            self.assertNotIn(f"typed.{name}", src)

    def test_builtin_ops_inventory(self):
        """core.ops.BUILTIN_OPS is the single contract for every builtin kind."""
        from codegen.library import CODEGEN_OPS
        from core.ops import BUILTIN_OPS, MUTATING_KINDS
        from interp.library import INTERP_OPS
        from sema.names.library import APIS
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
        missing = sorted(literal_kinds - set(BUILTIN_OPS))
        self.assertEqual([], missing, f"sema emits builtin kinds missing from core/ops.py: {missing}")

    def test_builtin_ops_enforced_dispatch_contract(self):
        """Every builtin kind has exactly one interpreter and one codegen handler; both dispatch tables are checked at import."""
        from codegen.builtins import CODEGEN_BUILTIN_OPS, lower_builtin, lower_slice_builtin
        from core.ops import BUILTIN_OPS
        from interp.builtins import INTERP_BUILTIN_OPS, eval_builtin
        self.assertEqual(set(BUILTIN_OPS), set(CODEGEN_BUILTIN_OPS))
        self.assertEqual(set(BUILTIN_OPS), set(INTERP_BUILTIN_OPS))
        for table in (CODEGEN_BUILTIN_OPS, INTERP_BUILTIN_OPS):
            for kind, handler in table.items():
                self.assertTrue(callable(handler), f"handler for {kind} is not callable")
        self.assertTrue(callable(lower_builtin) and callable(lower_slice_builtin) and callable(eval_builtin))
        # Dispatch actually goes through the registries (no private fallback branch left).
        expr = (ROOT / "codegen" / "expressions.py").read_text(encoding="utf-8")
        self.assertIn("lower_builtin(self, e, lib, typ)", expr)
        self.assertIn("lower_slice_builtin(self, e,", expr)
        self.assertNotIn("from codegen.library import lower", expr)
        self.assertNotIn("_lower_builtin_call", expr)
        self.assertNotIn("_lower_builtin_method", expr)
        machine = (ROOT / "interp" / "machine.py").read_text(encoding="utf-8")
        self.assertIn("eval_builtin(self, e, tf, env, call)", machine)
        self.assertIn('INTERP_BUILTIN_OPS["map_slot"]', machine)
        self.assertNotIn("evaluate_library", machine)

    def test_builtin_ops_metadata_drives_sema_contracts(self):
        """Ownership, effects, and thread-shared sets are derived from OpSpec, while APIS effects stay in sync with it."""
        from core.ops import BUILTIN_OPS
        from sema.facts.effects import OF_KIND, SHARED
        from sema.names.library import APIS
        from sema.owners.keeps import GIVEN, TAKEN
        self.assertEqual({"lib_" + kind: effect for effect, _p, _r, kind in APIS.values() if effect}, OF_KIND)
        self.assertEqual({kind for kind, spec in BUILTIN_OPS.items() if spec.category == "shared"}, set(SHARED))
        self.assertEqual({kind for kind, spec in BUILTIN_OPS.items() if spec.may_keep_operands}, set(GIVEN))
        self.assertEqual({kind for kind, spec in BUILTIN_OPS.items() if spec.may_consume_receiver}, set(TAKEN))
        self.assertEqual({
            "vec_push", "vec_resize", "array_of", "array_fill", "lib_insert", "lib_set_insert",
            "lib_chan_send", "lib_unwrap_or", "lib_box", "lib_box_into_raw", "lib_mutex_new", "lib_try",
        }, set(GIVEN))
        self.assertEqual({"lib_into_inner", "lib_unwrap_or"}, set(TAKEN))

    def test_mir_contract_is_explicit_and_isolated(self):
        """MIR is a separate, verified typed-CFG layer; it never depends on downstream compilers."""
        from dataclasses import fields
        from mir import MirFunction, MirProgram, SCALAR_TYPES
        from mir.ir import Block, Local
        self.assertTrue({"name", "params", "return_type", "locals", "blocks", "entry"} <= {f.name for f in fields(MirFunction)})
        self.assertTrue({"functions"} == {f.name for f in fields(MirProgram)})
        self.assertTrue({"label", "instructions", "terminator"} <= {f.name for f in fields(Block)})
        self.assertTrue({"name", "typ", "mutable", "kind"} <= {f.name for f in fields(Local)})
        self.assertIn("bool", SCALAR_TYPES)
        self.assertTrue("i64" in SCALAR_TYPES and "f64" not in SCALAR_TYPES)
        for rel in ("mir/ir.py", "mir/lower.py", "mir/verify.py", "mir/interpret.py"):
            text = (ROOT / rel).read_text(encoding="utf-8")
            for forbidden in ("from interp", "import interp", "from codegen", "import codegen",
                              "from runtime", "import runtime", "from tools", "import tools",
                              "from extensions", "import extensions"):
                self.assertNotIn(forbidden, text, f"{rel} must not depend on downstream layer {forbidden}")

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

    def test_the_map_is_complete(self):
        text = (ROOT / "ARCHITECTURE.md").read_text(encoding="utf-8")
        there = {f.name for f in ROOT.rglob("*") if f.is_file() and ".kaelo-cache" not in f.parts and ".git" not in f.parts}
        named = set(re.findall(r"`(?:[\w/]+/)?(\w+\.(?:py|c|cpp|klo|js|json|md))`", text))
        self.assertFalse(named - there, "ARCHITECTURE.md names files that are not there")
        ours = {f.name for f in (*sources("core", "syntax", "sema", "mir", "interp", "codegen", "tools"), *(ROOT / "runtime").glob("*.c*"), *(ROOT / "std").glob("*.klo"))} - {"__init__.py"}
        self.assertFalse(ours - named, "ARCHITECTURE.md does not say what these are for")


if __name__ == "__main__":
    unittest.main()
