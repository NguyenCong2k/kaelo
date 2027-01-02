"""The commands of `kaelo` and their options."""
from __future__ import annotations

import argparse
from importlib import import_module
import sys

from core.diagnostics import ParseError
from core.layout import TRIPLES, host_target
from syntax.modules import instead
from tools.report import Refused, print_diagnostic, print_json, refuse

TAKES_VALUE = {"--args", "--fn", "-o", "--out", "--expect"}  # these may start with '-'


def does_it(module, name):
    """The function that does a command. Its file is read when the command runs: `check` needs neither the interpreter nor LLVM."""
    return lambda ns: getattr(import_module(f"tools.{module}"), name)(ns)


def parser() -> argparse.ArgumentParser:
    top = argparse.ArgumentParser(prog="kaelo", description="The Kaelo compiler. 'kaelo run file.klo' runs a program.")
    commands = top.add_subparsers(dest="command", required=True, metavar="COMMAND")

    def command(name, does, work, *groups, file="file", optional=False):
        p = commands.add_parser(name, help=does, description=does)
        p.set_defaults(work=does_it(*work))
        p.add_argument(file, **({"nargs": "?"} if optional else {}))
        p.add_argument("--json", action="store_true", dest="json_mode", help="answer in JSON")
        if name != "outline":
            p.add_argument("-I", action="append", default=[], dest="include_dirs", metavar="FOLDER", help="look for C headers here")
        p.add_argument("--project", dest="project_path", metavar="TOML", help="use this kaelo.toml")
        if "extensions" in groups:
            p.add_argument("--ext", action="append", default=[], dest="enable_exts", metavar="NAME", help="turn an extension on")
            p.add_argument("--no-ext", action="append", default=[], dest="disable_exts", metavar="NAME", help="turn an extension off")
        if "link" in groups:
            p.add_argument("--link", action="append", default=[], dest="link_files", metavar="FILE", help="link a .c, .obj or .lib file too")
            p.add_argument("-L", action="append", default=[], dest="search_dirs", metavar="FOLDER", help="look for libraries here")
            p.add_argument("-l", action="append", default=[], dest="libs", metavar="LIB", help="link this library")
        return p

    p = command("run", "run a program, or one function of a file", ("run", "run"), "link")
    p.add_argument("--fn", metavar="NAME", help="call only this function, in the interpreter")
    p.add_argument("--args", default="", metavar="VALUES", help='what the function takes, such as "2, [1.5, 3]"')
    p.add_argument("--interp", action="store_true", help="run the program in the interpreter")
    p.epilog = "What follows '--' goes to the program: kaelo run file.klo -- one two"

    p = command("trace", "follow one interpreted call and report its steps as JSON", ("trace", "trace"))
    p.add_argument("--fn", required=True, metavar="NAME")
    p.add_argument("--args", default="", help="as for run --fn")
    p.add_argument("--watch", action="append", default=[], help="variable to show (repeat for more)")
    p.add_argument("--until", help="keep the last steps up to an error or the first match, e.g. 'sum < 0' or 'out[7] == 9'")
    p.add_argument("--slice", dest="slice_target", help="dynamic backward slice: 'error', 'result', or a variable name such as 'total' or 'calc::out'")
    p.add_argument("--skip", type=int, default=0, help="skip the first N events")
    p.add_argument("--limit", type=int, default=100, help="show at most N events (1 to 500)")
    p.set_defaults(json_mode=True)

    p = command("test", "run the tests, and call every function with made-up values", ("tests", "test"), "extensions", "link", file="target", optional=True)
    p.add_argument("--filter", metavar="NAME", help="only tests and functions with this in their name")
    p.add_argument("--no-auto", action="store_true", help="only the written tests")
    p.add_argument("--cases", type=int, default=100, metavar="N", help="how often each function is called (100)")
    p.add_argument("--seed", type=lambda s: int(s, 0), metavar="N", help="repeat what was random")
    p.add_argument("--strict", action="store_true", help="fail also for what only deserves a look, such as average([])")
    p.add_argument("--parity", action="store_true", help="run the tests in a release build too")

    p = command("check", "look for mistakes, without building", ("check", "check"), "extensions")
    p.add_argument("--copies", action="store_const", const="show", help="list where a whole list or text is copied without 'clone'")
    p.add_argument("--no-copies", action="store_const", const="refuse", dest="copies", help="such a copy is an error")

    p = command("safety", "diagnose possible error stops separately from contracts", ("safety", "safety"), "extensions")
    p.add_argument("--fn", metavar="NAME", help="only functions matching this name")

    p = command("diagnose", "verify contracts, shrink counterexamples, and replay causal traces as JSON", ("diagnose", "diagnose"), "extensions")
    p.add_argument("--fn", metavar="NAME", help="only functions matching this name")
    p.add_argument("--limit", type=int, default=5, help="maximum counterexamples to replay with causal trace (5)")
    p.add_argument("--trace-limit", type=int, default=40, help="maximum causal trace steps per counterexample (40)")
    p.set_defaults(json_mode=True)

    p = command("build", "make a program (.exe) or a library (.dll, .so)", ("build", "build"), "extensions", "link", optional=True)
    p.add_argument("-o", "--out", metavar="FILE", help="what to write; the ending says what it is: .exe .dll .so .obj .o .ll")
    p.add_argument("--emit", choices=("exe", "dll", "so", "obj", "ll"), help="what to make, if the ending does not say it")
    p.add_argument("--debug", action="store_true", help="for a debugger: not optimized, and every contract is checked")
    p.add_argument("--keep-ensure", action="store_true", help="the finished program checks each 'ensure' that is not proven")
    p.add_argument("--keep-contracts", action="store_true", help="also keep 'require' checks unless all callers are proven safe, includes --keep-ensure")
    p.add_argument("--fast", action="store_true", help="+ - * wrap around instead of stopping the program when a result does not fit")
    p.add_argument("--sanitize", choices=("address", "thread"), help="stop where memory is used wrongly, or where two threads use the same memory at once: "
                                                                     "for programs that call C, and to test Kaelo itself")
    p.add_argument("--with-test", action="store_true", help="run the tests first")
    default_target = host_target() or "win64"
    p.add_argument("--target", choices=tuple(dict.fromkeys(("win64", *TRIPLES))), default=default_target, help=f"the system it is for ({default_target})")
    p.add_argument("--cpu", choices=("avx2", "neon", "generic"), help="what the processor must have")
    p.add_argument("--bindgen", metavar="py,cs", help="write Python or C# code that calls the library")
    p.add_argument("--debug-traps", action="store_true", help="a library says why and where it stops")
    p.add_argument("--no-heap-stats", action="store_true", help="a library does not count its memory")
    p.add_argument("--unchecked-entry", action="store_true", help="do not check 'require' of @export_c functions")
    from extensions.registry import build_default_registry
    build_default_registry().add_build_args(p)
    p.add_argument("--cert", action="store_true", help="write a note next to it: what it uses, what is proven of it, and how it was made")

    p = command("cert", "is a built file what the note next to it says? This builds it again and compares", ("cert", "cert"))
    p.add_argument("--root", metavar="FOLDER", help="the folder a note may look in, when its source lies outside the note's folder or project")

    p = command("decisions", "compare the check decisions recorded by two builds", ("decisions", "compare"), file="before")
    p.add_argument("after", help="second build --json report or .cert.json note")

    p = command("contract", "did the contracts change, and would 'ensure' notice a wrong function?", ("contract", "contract"))
    p.add_argument("--fn", metavar="NAME", help="only this function")
    p.add_argument("--expect", metavar="HASH", help="fail if the contracts are not those with this number")
    p.add_argument("--cases", type=int, default=100, metavar="N", help="how often each wrong version is called (100)")

    p = command("diff", "say what a new version of a file does differently, and for which input", ("diff", "diff"), file="old")
    p.add_argument("new", help="the new version")
    p.add_argument("--cases", type=int, default=300, metavar="N", help="how often each function is called (300)")

    p = command("fmt", "lay out the files of a folder in the one way there is", ("fmt", "fmt"), file="target")
    p.add_argument("--check", action="store_true", help="change nothing, and fail if a file is laid out differently")

    p = command("replace-fn", "put a new function in the place of one, if the program and its contracts stay right", ("fmt", "replace_fn"))
    p.add_argument("name", help="the function, or Type.function")
    p.add_argument("--with", dest="new", metavar="FILE", help="where the new function stands; without it, it is read from the input")
    p.add_argument("--allow-contract-change", action="store_true", help="allow modifying require, ensure, or uses clauses")
    p.add_argument("--strict", action="store_true", help="also refuse if any previously proven obligation becomes unproven or if new ??? holes are introduced")

    command("outline", "show what the files of a folder offer, without the bodies", ("outline", "outline"), file="target")

    does = "answer the questions of a program that writes code (Model Context Protocol)"
    commands.add_parser("mcp", help=does, description=does).set_defaults(work=does_it("mcp", "serve"), json_mode=False)
    does = "answer the questions of an editor (Language Server Protocol)"
    commands.add_parser("lsp", help=does, description=does).set_defaults(work=does_it("lsp", "serve"), json_mode=False)
    return top


def main(argv: list[str] | None = None) -> int:
    for stream in (sys.stdout, sys.stderr):  # a console of another language must not stop an error message
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    instead.clear()  # 'kaelo mcp' comes here often
    words = list(sys.argv[1:] if argv is None else argv)
    end = words.index("--") if "--" in words else len(words)
    words, program_args = words[:end], words[end + 1:]
    for i in range(len(words) - 2, -1, -1):
        if words[i] in TAKES_VALUE and words[i].startswith("--"):
            words[i:i + 2] = [f"{words[i]}={words[i + 1]}"]
    ns = parser().parse_args(words)
    ns.program_args = program_args
    try:
        if program_args and ns.command != "run":
            refuse("only 'kaelo run' passes something on after '--'")
        try:
            return ns.work(ns)
        except ParseError as why:
            raise Refused(why.diagnostic) from None
    except Refused as no:
        if ns.json_mode:
            print_json({"ok": False, **no.more, "diagnostics": [d.to_dict() for d in no.diagnostics]})
        else:
            sys.stdout.flush()
            for d in no.diagnostics:
                print_diagnostic(d)
        return 1
