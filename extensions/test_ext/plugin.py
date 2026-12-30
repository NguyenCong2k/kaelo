"""@test: tests are not part of what is built."""

from core.tree import replace
from extensions.registry import KaeloExtension


def without_tests(program, context):
    if context.mode == "test":
        return program

    def rest(p):
        return replace(p, functions=tuple(f for f in p.functions if not any(a.name == "test" for a in f.attributes)))
    return replace(rest(program), modules=tuple(replace(u, program=rest(u.program)) for u in program.modules))


EXTENSION = KaeloExtension(name="test", attributes=("test",), priority=10, default_modes=("test", "debug", "release"), on_ast=without_tests)
