"""What to write instead: names that people and models bring from other languages, and names that are nearly right."""
from __future__ import annotations

from core.types import is_a

from syntax.old_words import WORDS

FUNCTIONS = {
    "printf": "print(f\"...\")", "println": "print(value)", "echo": "print(value)", "puts": "print(value)", "log": "print(value)",
    "format": "f\"...{value}...\"", "sprintf": "f\"...{value}...\"", "str": "f\"{value}\"", "String": "f\"{value}\"",
    "int": "text.to_int()' for a text, or 'x as int", "float": "text.to_float()' for a text, or 'x as float",
    "len": "value.len", "sizeof": "value.len", "list": "(a..b).to_list()' or '[]", "vec": "[a, b, c]", "dict": "{}", "map": "list.map(|x| ...)",
    "set": "items.to_set()", "pow": "x.pow(n)", "sqrt": "x.sqrt()", "round": "x.round()", "floor": "x.floor()", "ceil": "x.ceil()",
    "open": "fs.read_file(path)", "read_file": "fs.read_file(path)", "write_file": "fs.write_file(path, text)",
    "file_exists": "fs.exists(path)", "safe_path": "fs.safe_path(folder, name)", "read_line": "io.read_line()", "sum": "list.sum()",
    "sorted": "list.sorted()", "reversed": "list.reversed()", "range": "a..b", "enumerate": "for i, x in list", "zip": "a.zip(b)",
    "filter": "list.filter(|x| ...)", "any": "list.any(|x| ...)", "all": "list.all(|x| ...)", "bool": "x != 0", "append": "list.push(value)",
    "today": "clock.today()", "date": "clock.today()", "datetime": "clock.date_time()", "date_time": "clock.date_time()",
    "randint": "random(a..=b)", "assertEqual": "assert_eq(a, b)", "assert_ne": "assert(a != b)", "sort_by": "items.sort_by(|a, b| a < b)", "count_if": "items.count(|x| ...)", "type": "the name of the type, written in the code", "Some": "the value itself", "Ok": "the value itself",
    "Err": "fail error", "raise": "fail error", "throw": "fail error",
}
PARTS = {
    "io.print": "print(value)", "io.println": "print(value)", "io.write": "write(text)", "io.input": "input()", "io.readline": "io.read_line()",
    "fs.open": "fs.read_file(path)", "fs.read": "fs.read_file(path)", "fs.write": "fs.write_file(path, text)", "fs.read_to_string": "fs.read_file(path)",
    "fs.read_text": "fs.read_file(path)", "fs.append": "fs.append_file(path, text)", "fs.delete": "fs.remove(path)", "fs.unlink": "fs.remove(path)",
    "fs.rename": "fs.move(path, new_path)", "fs.mkdir": "fs.make_folder(path)", "fs.create_dir": "fs.make_folder(path)",
    "fs.create_dir_all": "fs.make_folder(path)", "fs.list_dir": "fs.list(folder)", "fs.read_dir": "fs.list(folder)", "fs.listdir": "fs.list(folder)",
    "fs.is_dir": "fs.is_folder(path)", "proc.exec": "proc.run(program, words)", "proc.spawn": "proc.run(program, words)", "proc.exit": "exit(code)",
    "fs.file_exists": "fs.exists(path)", "env.get": "env.var(name)", "clock.now": "now()",
    "clock.sleep": "sleep(seconds)", "clock.time": "now()", "env.argv": "env.args()",
    "clock.timestamp": "clock.unix()", "clock.epoch": "clock.unix()", "clock.local": "clock.date_time()", "clock.datetime": "clock.date_time()",
    "clock.date": "clock.today()", "fs.lines": "fs.read_file(path).lines()", "fs.read_lines": "fs.read_file(path).lines()",
    "json.parse": "json.read(text)", "json.stringify": "json.write(value)", "json.loads": "json.read(text)", "json.dumps": "json.write(value)",
    "fs.basename": "fs.file_name(path)", "fs.name": "fs.file_name(path)", "fs.dirname": "fs.parent(path)", "fs.folder": "fs.parent(path)",
    "fs.ext": "fs.extension(path)", "fs.file_size": "fs.size(path)", "fs.list_all": "fs.walk(folder)", "fs.glob": "fs.walk(folder)",
    "fs.copy_file": "fs.copy(path, new_path)", "fs.mtime": "fs.modified(path)", "fs.path_join": "fs.join(folder, name)",
}
EVERY = {
    "unwrap_or": "value ?? other", "unwrap": "value ?? panic(\"why\")", "expect": "value ?? panic(\"why\")", "ok_or": "value ?? fail error",
    "unwrap_or_else": "value ?? other", "unwrap_or_default": "value ?? other", "getOrDefault": "m.get(key) ?? other",
    "length": "value.len", "size": "value.len", "count": "value.len", "len": "value.len", "isEmpty": "x.is_empty()", "empty": "x.is_empty()",
    "copy": "x.clone()", "to_owned": "x.clone()", "toString": "x.to_string()", "iter": "the list itself", "into_iter": "the list itself",
    "iter_mut": "for mut x in list", "collect": "the list itself", "as_ref": "the value itself", "as_mut": "the value itself",
    "wrapping_add": "a +% b", "wrapping_sub": "a -% b", "wrapping_mul": "a *% b", "toFixed": "f\"{x:.2}\"", "fixed": "f\"{x:.2}\"",
    "partial_cmp": "a.cmp(b)", "total_cmp": "a.cmp(b)",
}
METHODS = {
    "text": {"append": "s += text", "push": "s += text", "add": "s += text", "concat": "a + b", "push_str": "s += text",
             "startsWith": "s.starts_with(x)", "startswith": "s.starts_with(x)", "endsWith": "s.ends_with(x)", "endswith": "s.ends_with(x)",
             "indexOf": "s.find(x)", "index": "s.find(x)", "strip": "s.trim()", "toUpperCase": "s.upper()", "to_uppercase": "s.upper()",
             "to_upper": "s.upper()", "toLowerCase": "s.lower()", "to_lowercase": "s.lower()", "to_lower": "s.lower()", "includes": "s.contains(x)",
             "substring": "s[a..b]", "slice": "s[a..b]", "split_whitespace": "s.words()", "parse": "s.to_int()", "parse_int": "s.to_int()",
             "parse_i64": "s.to_int()", "parse_f64": "s.to_float()", "parse_float": "s.to_float()", "bytes": "s.as_bytes()",
             "rfind": "s.find_last(x)", "lastIndexOf": "s.find_last(x)", "last_index_of": "s.find_last(x)"},
    "list": {"append": "v.push(x)", "push_back": "v.push(x)", "add": "v.push(x)", "includes": "v.contains(x)", "has": "v.contains(x)",
             "indexOf": "v.index_of(x)", "index": "v.index_of(x)", "peek": "v.last()", "top": "v.last()", "back": "v.last()", "front": "v.first()",
             "some": "v.any(f)", "every": "v.all(f)", "findIndex": "v.position(f)", "forEach": "for x in v { ... }", "for_each": "for x in v { ... }",
             "reduce": "v.fold(start, f)", "shift": "v.pop_front()", "popleft": "v.pop_front()", "unshift": "v.push_front(x)", "concat": "a + b",
             "slice": "v[a..b]", "subslice": "v[a..b]", "try_pop": "v.pop()", "extend_from_slice": "v.extend(items)",
             "dedup": "v.unique()", "distinct": "v.unique()", "uniq": "v.unique()", "groupBy": "v.group_by(f)", "group": "v.group_by(f)",
             "flat_map": "v.map(f).flatten()", "flatMap": "v.map(f).flatten()", "flat": "v.flatten()", "mean": "v.average()", "avg": "v.average()"},
    "map": {"has": "m.contains(key)", "contains_key": "m.contains(key)", "containsKey": "m.contains(key)", "put": "m[key] = value",
            "set": "m[key] = value", "add": "m[key] = value", "delete": "m.remove(key)", "entries": "m.items()", "iter": "for (k, v) in m",
            "entry": "m[key] += x", "merge": "m.extend(other)", "update": "m.extend(other)",
            "sorted": "m.items().sorted()", "map": "m.items().map(f)", "filter": "m.items().filter(f)"},
    "set": {"add": "s.insert(x)", "push": "s.insert(x)", "append": "s.insert(x)", "has": "s.contains(x)", "includes": "s.contains(x)",
            "delete": "s.remove(x)", "discard": "s.remove(x)", "to_vec": "s.to_list()",
            "intersect": "a.intersection(b)", "minus": "a.difference(b)", "subtract": "a.difference(b)", "issubset": "a.is_subset(b)",
            "update": "s = s.union(other)", "merge": "s = s.union(other)", "extend": "s = s.union(other)",
            "sorted": "s.to_list().sorted()", "map": "s.to_list().map(f)", "filter": "s.to_list().filter(f)"},
}
NAMES = {
    "True": "true", "False": "false", "null": "None", "nil": "None", "nullptr": "None", "none": "None", "this": "self",
    "path": "fs.join(folder, name)", "os": "fs", "date": "clock.today()", "random": "random(1..=6)' or 'random(items)", "datetime": "clock.date_time()", "time": "clock",
}
OPERATORS = {  # what an operator was meant to do with two values of this type, or with one and a number
    ("Date", "-"): ("b.days_until(a)", "a.add_days(-count)"), ("Date", "+"): (None, "a.add_days(count)"),
    ("DateTime", "-"): ("b.seconds_until(a)", "a.add_seconds(-count)"), ("DateTime", "+"): (None, "a.add_seconds(count)"),
    ("Set", "+"): ("a.union(b)", None), ("Set", "|"): ("a.union(b)", None), ("Set", "&"): ("a.intersection(b)", None), ("Set", "-"): ("a.difference(b)", None),
}
HAS = {  # the methods that a program needs most, by what the value is
    "list": "push, pop, insert, remove, contains, index_of, get, first, last, map, filter, any, all, find, position, count, fold, sort, sorted, "
            "sort_by, sort_by_key, reversed, shuffle, unique, counts, group_by, partition, flatten, sum, average, min, max, join, zip, extend, truncate, is_empty, clear, clone",
    "text": "contains, find, find_last, split, trim, lines, words, chars, replace, starts_with, ends_with, upper, lower, capitalize, to_int, to_float, repeat, is_empty",
    "map": "get, insert, remove, contains, keys, values, items, extend, is_empty, clear, clone",
    "set": "insert, remove, contains, union, intersection, difference, is_subset, to_list, is_empty, clear, clone",
    "number": "abs, min, max, clamp, pow, sqrt, floor, ceil, round, to_string",
}
TESTS = {"list": "not {}.is_empty()", "text": "not {}.is_empty()", "map": "not {}.is_empty()", "set": "not {}.is_empty()", "number": "{} != 0"}


def foreign_word(name: str) -> str | None:
    found = WORDS.get(name)
    return found and ("write " + found if found[0] == "'" or " " in found else f"write '{found}'")


def condition(typ: str, kind: str | None, text: str) -> str | None:
    """What a value that is not a bool was probably meant to ask."""
    test = "{}.is_some()" if is_a(typ, "Option") else "{}.is_ok()" if is_a(typ, "Result") else TESTS.get(kind)
    return test and f"write '{test.format(text)}'"


def in_part(part: str, name: str, known) -> str:
    """The function of `fs`, `io`, .. that was probably meant."""
    found = PARTS.get(f"{part}.{name}") or (closest(name, known) and f"{part}.{closest(name, known)}(...)")
    return f"write '{found}'" if found else f"it has {', '.join(known)}"


def closest(name: str, known) -> str | None:
    from difflib import get_close_matches  # only for a mistake
    found = get_close_matches(name, [k for k in known if not k.startswith("__")], 1, 0.75)
    return found[0] if found else None


def method(kind: str | None, name: str) -> str | None:
    """How a method of a number, text, list, map, set or an optional value is written, if not like `name`."""
    found = METHODS.get(kind, {}).get(name) or EVERY.get(name)
    if found:
        return f"write '{found}'"
    has = HAS.get(kind)
    near = has and closest(name, has.split(", "))
    if near == name:
        return f"'.{name}()' is there for some {kind}s only, such as those of numbers"
    return f"did you mean '.{near}()'?" if near else has and f"a {kind} has: {has}"


def say(table: dict, name: str) -> str | None:
    return f"write '{table[name]}' instead of '{name}'" if name in table else None
