"""Offline consistency checks for this source distribution (Python 3.11+).

This script checks source files, not proof terms. Use Lake and Comparator
for elaboration and verification.
"""
import csv
import hashlib
import json
import re
import tomllib
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def check(test, detail):
    if not test:
        raise SystemExit(f"error: {detail}")


def source_modules():
    paths = [p for p in ROOT.rglob("*.lean")
             if not set(p.relative_to(ROOT).parts) & {".git", ".lake"}]
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in paths}
    check(len(paths) == len(modules) == 8757, "unexpected Lean source inventory")
    check(len(set(m.casefold() for m in modules)) == len(modules), "module name collision")
    return modules


def strip_header_comments(source):
    while True:
        source = source.lstrip()
        if source.startswith("--"):
            source = source.partition("\n")[2]
        elif source.startswith("/-") and not source.startswith(("/-!", "/--")):
            depth = 1
            for m in re.finditer(r"/-|-/", source[2:]):
                depth += 1 if m.group() == "/-" else -1
                if not depth:
                    source = source[m.end()+2:]
                    break
            else:
                raise ValueError("unterminated header comment")
        else:
            return source


def check_sources(modules):
    graph = {}
    pattern = re.compile(r"^(?:(?:public|private|meta) +)*import +(?:all +)?([\w.]+)", re.M)
    with (ROOT / "provenance/ports.tsv").open(encoding="utf-8") as f:
        records = {r["module"]: r for r in csv.DictReader(f, delimiter="\t")}
    check(records.keys() == {n for n in modules if n.startswith("OAI.")}, "OAI inventory")
    external = {"Mathlib", "Init", "Std", "Lean", "TauCeti", "CFSG"}
    for name, path in modules.items():
        check(not path.is_symlink(), f"symbolic link {name}")
        data = path.read_bytes()
        text = data.decode("utf-8")
        check(re.match(r"module\b", strip_header_comments(text)), f"module header {name}")
        lines = data.count(b"\n") + int(not data.endswith(b"\n"))
        check(lines <= 10000, f"source length {name}")
        if name in records:
            check(hashlib.sha256(data).hexdigest() == records[name]["committed_sha256"],
                  f"source digest {name}")
        imports = set(pattern.findall(text))
        if name == "TameChallenge":
            check(lines <= 1000 and len(data) <= 100 * 1024, "challenge size")
            check(imports and all(n.startswith("Mathlib.") for n in imports), "challenge imports")
            check(text.count("by sorry") == 3, "challenge statements")
        for dep in imports:
            check(dep in modules or dep.split(".")[0] in external, f"{name} imports {dep}")
        graph[name] = imports & modules.keys()
    list(TopologicalSorter(graph).static_order())
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    defaults = set(config["defaultTargets"])
    roots = set()
    for lib in config["lean_lib"]:
        if lib["name"] in defaults:
            for glob in lib.get("globs", [lib["name"]]):
                if glob.endswith(".+"):
                    roots.update(n for n in modules if n.startswith(glob[:-1]))
                else:
                    roots.add(glob)
    reached = set()
    while roots:
        n = roots.pop()
        reached.add(n)
        roots.update(graph[n] - reached)
    check(reached == modules.keys() - {"TameChallenge"}, "default build coverage")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    deps = {p["name"]: p for p in manifest["packages"]}
    check(manifest["name"] == config["name"] and len(deps) == 11, "Lake manifest")
    for dep in deps.values():
        check(dep["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", dep["rev"])
              and re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", dep["url"]), dep["name"])
    for spec in config["require"]:
        p = deps[spec["name"]]
        check(p["rev"] == spec["rev"] and p["url"] == spec["git"], spec["name"])
    comp = json.loads((ROOT / "comparator.json").read_text())
    for field in ["challenge_module", "solution_module"]:
        src = modules[comp[field]].read_text()
        for name in comp["theorem_names"]:
            ns, base = name.rsplit(".", 1)
            check(f"namespace {ns}" in src and re.search(rf"^theorem {base}\b", src, re.M), name)
    print(f"{len(modules)} modules, {len(reached)} in the default build, "
          f"{len(records)} arithmetic source digests, {len(deps)} pinned Git packages.")
    print("Source checks passed. Proof verification requires Lean.")


if __name__ == "__main__":
    check_sources(source_modules())
