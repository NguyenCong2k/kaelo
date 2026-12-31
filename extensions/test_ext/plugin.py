"""@test: tests are not part of what is built."""

from core.diagnostics import Diagnostic, ErrorCode
from core.tree import replace
from extensions.registry import KaeloExtension


def without_tests(program, context):
    if context.mode == "test":
        return program

    def rest(p):
        return replace(p, functions=tuple(f for f in p.functions if not any(a.name == "test" for a in f.attributes)))
    return replace(rest(program), modules=tuple(replace(u, program=rest(u.program)) for u in program.modules))


def validate_test(fn, attr) -> list[Diagnostic]:
    """Validate @test arguments and signature; this extension owns the meaning, not sema."""
    out: list[Diagnostic] = []

    def add(code, message, node, fix=None):
        out.append(Diagnostic(code, message, span=getattr(node, "span", None),
                              node_id=getattr(node, "node_id", None), suggested_fix=fix))

    given = dict(attr.args)
    if getattr(fn, "return_type", None) is not None:
        add(ErrorCode.E211_RETURN_TYPE, f"the test '{fn.name}' returns something", fn,
            "remove '-> ...'; use assert_eq(...)")
    if len(given) > 1 or given and next(iter(given)) not in ("stops", "fuzz"):
        add(ErrorCode.E220_BAD_ATTRIBUTE,
            'a test is one of: @test, @test(stops = "part of the message"), @test(fuzz = 100)', attr)
    elif "stops" in given:
        if not isinstance(given["stops"], str):
            add(ErrorCode.E220_BAD_ATTRIBUTE, "'stops' is a part of the message the program ends with", attr,
                'write @test(stops = "out of bounds"), or "" for any message')
        if getattr(fn, "params", ()):
            add(ErrorCode.E210_BAD_CALL, f"the test '{fn.name}' has to stop, so it takes no arguments", fn)
    elif "fuzz" in given:
        if type(given["fuzz"]) is not int or given["fuzz"] < 1:
            add(ErrorCode.E220_BAD_ATTRIBUTE, "'fuzz' is how often the test runs, 1 or more", attr,
                "write @test(fuzz = 100)")
        if [(p.mode, p.type) for p in getattr(fn, "params", ())] != [("inout", "Rng")]:
            add(ErrorCode.E204_TYPE_MISMATCH,
                f"the test '{fn.name}' runs with random values and takes 'mut rng: Rng'", fn,
                f"write 'fn {fn.name}(mut rng: Rng)'")
    return out


EXTENSION = KaeloExtension(name="test", attributes=("test",), priority=10, default_modes=("test", "debug", "release"),
                           on_ast=without_tests, validate_attribute=validate_test)
