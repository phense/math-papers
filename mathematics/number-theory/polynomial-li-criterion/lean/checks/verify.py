#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
"""Audit the polynomial Li package. Run lake build, then
lake env python3 checks/verify.py --jobs 12 --replay.

Re-elaborate the entire local library into a new temporary directory. Compare
theorems with independent formulas and check the axiom lists. With --replay,
also verify the union of the dependency closures from an empty Lean kernel.

Adapted from the MertensFareyLi verification script by Peter Hense.
"""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
NAME = "PolynomialLiCriterion"
CHECKS = Path("checks")
TOOLCHAIN = "leanprover/lean4:v4.36.0"
REVISIONS = {
    "FormalPapers": "5db6070952aefa02768874818dcfe51087ffacb2",
    "mathlib": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
}
OPTIONS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true",
           "-DwarningAsError=true", "-Dpp.unicode.fun=true"]
STANDARD = "propext, Classical.choice, Quot.sound"
PILLAR = "PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝"
FREE = {"PolynomialLi.BoundedGaps", "PolynomialLi.Polygon.Idx"}
CANONICAL = {"PolynomialLi.Unconditional.polynomial_pos",
             "PolynomialLi.Unconditional.polynomial_test"}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(message)


def pins() -> None:
    require(Path("lean-toolchain").read_text().strip() == TOOLCHAIN, "Toolchain pin changed")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.36.0,"), version)
    print(version, flush=True)
    manifest = json.loads(Path("lake-manifest.json").read_text())
    packages = {p["name"]: p for p in manifest["packages"]}
    for name, rev in REVISIONS.items():
        require(packages[name]["rev"] == rev, f"Unexpected {name} revision")
        path = Path(manifest["packagesDir"]) / name
        if (path / ".git").exists():
            active = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True)
            require(active.strip() == rev, f"Wrong checkout for {name}")
    url = "https://github.com/google-deepmind/formal-papers.git"
    lake = Path("lakefile.toml").read_text()
    require(packages["FormalPapers"]["url"] == url and url in lake
            and REVISIONS["FormalPapers"] in lake, "FormalPapers URL or pin changed")


def code(path: Path) -> str:
    return re.sub(r"/-.*?-/|--[^\n]*", " ", path.read_text(), flags=re.S)


def declarations(path: Path) -> list[str]:
    """Collect every explicitly declared, public constant in a project module."""
    scope, result = [], []
    for line in code(path).splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        if line.startswith("end "):
            require(scope.pop() == line.split()[1], f"Unmatched namespace in {path}")
        match = re.match(r"^(?:@\[[^]]+\] |noncomputable )*(?:def|theorem|lemma|abbrev|structure) (\S+)", line)
        if match:
            result.append(".".join([*scope, match[1]]))
    require(not scope, f"Unclosed namespace in {path}")
    return result


def modules() -> dict[str, Path]:
    files = [Path(NAME + ".lean"), *sorted(Path(NAME).rglob("*.lean"))]
    sources = {".".join(p.with_suffix("").parts): p for p in files}
    graph = {}
    for module, path in sources.items():
        src = code(path)
        forbidden = re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|partial|run_cmd)\b", src)
        require(not forbidden, f"{path} contains {forbidden}")
        graph[module] = re.findall(r"^(?:public )?import (PolynomialLiCriterion\.\S+)$", src, re.M)
        if "PaperLib.NumberTheory.LSeries.RiemannHypothesis" in src:
            require(module == NAME + ".Unconditional", f"Direct pillar import in {path}")
    seen, todo = set(), [NAME]
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(graph[key])
    require(seen == set(graph), f"Library modules outside root imports: {set(graph) - seen}")
    return {s: sources[s] for s in TopologicalSorter(graph).static_order()}


def expected(names: list[str]) -> str:
    lines = []
    for name in names:
        if name in FREE:
            lines.append(f"'{name}' does not depend on any axioms")
        else:
            deps = STANDARD + (", " + PILLAR if name in CANONICAL else "")
            lines.append(f"'{name}' depends on axioms: [{deps}]")
    return "\n".join(lines)


def audit(args: argparse.Namespace, dest: Path) -> None:
    pins()
    sources = modules()
    names = [name for path in sorted(sources.values()) for name in declarations(path)]
    axioms = CHECKS / "Axioms.lean"
    replay = CHECKS / "Replay.lean"
    roots = re.findall(r"^#print axioms (\S+)$", axioms.read_text(), re.M)
    replayed = re.findall(r"^  \x60([\w.]+)[,\]]$", replay.read_text(), re.M)
    require(names == roots == replayed and len(set(names)) == len(names), "Audit lists differ")
    require(FREE | CANONICAL <= set(names), "Missing exceptions")
    require((CHECKS / "Axioms.txt").read_text().split() == expected(names).split(),
            "Recorded axiom lists differ from the permitted sets")

    path = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    built = (ROOT / ".lake/build/lib/lean").resolve()
    require(built in path, "Run this with 'lake env python3 checks/verify.py' after 'lake build'.")
    paths = [dest, *(p for p in path if p != built)]
    require(not any((p / NAME).exists() or (p / (NAME + ".olean")).exists() for p in paths),
            "Another package copy is visible on the search path")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    lean = ["lean", f"-j{args.jobs}", *OPTIONS]
    for i, (name, src) in enumerate(sources.items(), start=1):
        output = dest / src.with_suffix(".olean")
        output.parent.mkdir(exist_ok=True, parents=True)
        print(f"[{i}/{len(sources)}] {name}", flush=True)
        subprocess.run([*lean, "-o", output, src], env=env, check=True)
    subprocess.run([*lean, CHECKS / "Statements.lean"], env=env, check=True)
    result = subprocess.run([*lean, axioms], env=env, text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    require(result.stdout.split() == expected(names).split(), "Unexpected #print axioms output")
    print(f"Checked {len(sources)} modules and {len(names)} distinct named declarations.", flush=True)
    if args.replay:
        subprocess.run([*lean, replay], env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", default=12, type=int)
    parser.add_argument("--replay", action="store_true")
    os.chdir(ROOT)
    with tempfile.TemporaryDirectory(prefix="li-audit-", dir=".lake") as temp:
        audit(parser.parse_args(), Path(temp).resolve())
