#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-4.0
"""Run 'lake build', then 'lake env python3 checks/verify.py' from the package root.

This re-elaborates all local Lean sources into an empty directory, runs the
statement comparisons and checks the exact axiom lists. Add --replay to send
the union of the proof dependencies through an empty Lean kernel as well.
"""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
NAME = "MertensFareyLi"
GROUPS = "MertensBounds FareyFranelLandau LiCriterion Core Unconditional".split()
STANDARD = "propext, Classical.choice, Quot.sound"
EXTRA = "PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝"
OPTIONS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true",
           "-DwarningAsError=true", "-Dpp.unicode.fun=true"]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(message)


def modules() -> dict[str, Path]:
    files = [Path(NAME + ".lean"), *sorted(Path(NAME).rglob("*.lean"))]
    sources = {".".join(p.with_suffix("").parts): p for p in files}
    graph = {}
    for module, path in sources.items():
        src = path.read_text()
        code = re.sub(r"/-.*?-/|--[^\n]*", " ", src, flags=re.S)
        found = re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|partial)\b", code)
        require(not found, f"{path} contains {found}")
        if module == NAME:
            require(not re.search(r"^(?:def |theorem |lemma |@|noncomputable )", code, re.M),
                    "The root is expected to contain only imports")
        graph[module] = re.findall(r"^(?:public )?import (MertensFareyLi\.\S+)$", src, re.M)
    return {s: sources[s] for s in TopologicalSorter(graph).static_order()}


def audit(args: argparse.Namespace, dest: Path) -> None:
    path = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    built = (ROOT / ".lake/build/lib/lean").resolve()
    require(built in path, "Run this with 'lake env python3 checks/verify.py' after 'lake build'.")
    paths = [dest, *(p for p in path if p != built)]
    require(not any((p / NAME).exists() or (p / (NAME + ".olean")).exists() for p in paths),
            "Another package copy is visible on the search path")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    lean = ["lean", f"-j{args.jobs}", *OPTIONS]
    sources = modules()
    require(set(sources) == {NAME, *(NAME + "." + g for g in GROUPS)},
            "Unexpected or missing library module")
    for i, (name, src) in enumerate(sources.items(), start=1):
        output = dest / src.with_suffix(".olean")
        output.parent.mkdir(exist_ok=True, parents=True)
        print(f"[{i}/{len(sources)}] {name}", flush=True)
        subprocess.run([*lean, "-o", output, src], env=env, check=True)
    subprocess.run([*lean, "checks/Statements.lean"], env=env, check=True)
    names = []
    for group in GROUPS:
        check = Path("checks") / (group + ".lean")
        roots = re.findall(r"^#print axioms (\S+)$", check.read_text(), re.M)
        source = (Path(NAME) / (group + ".lean")).read_text()
        namespaces = re.findall(r"^namespace (\S+)$", source, re.M)
        require(len(namespaces) == 1, f"Review the namespaces of {group}")
        decls = re.findall(r"^(?:@\[[^]]+\] |noncomputable )*(?:def |theorem |lemma )(\S+)",
                           source, re.M)
        require(roots == [namespaces[0] + "." + s for s in decls],
                f"Public declarations and axiom checks differ for {group}")
        require(bool(roots), f"No assertions in {check}")
        result = subprocess.run([*lean, check], env=env, text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        expect = STANDARD + (", " + EXTRA if group == "Unconditional" else "")
        lines = [f"'{s}' depends on axioms: [{expect}]" for s in roots]
        require(result.stdout.split() == "\n".join(lines).split(), f"Unexpected output of {check}")
        names.extend(roots)
    replay = Path("checks/Replay.lean")
    roots = re.findall(r"^  \x60(MathPapers\.MertensFareyLi\.[\w.]+)[,\]]$", replay.read_text(), re.M)
    require(names == roots and len(set(names)) == len(names), "Replay and axiom lists differ")
    print(f"Checked {len(sources)} local modules and {len(names)} distinct public declarations.", flush=True)
    if args.replay:
        subprocess.run([*lean, replay], env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", default=12, type=int)
    parser.add_argument("--replay", action="store_true")
    os.chdir(ROOT)
    with tempfile.TemporaryDirectory(prefix="mertens-audit-", dir=".lake") as temp:
        audit(parser.parse_args(), Path(temp).resolve())
