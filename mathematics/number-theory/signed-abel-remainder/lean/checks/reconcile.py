"""Reconcile Lean's logs with the source, root and result inventories."""

from collections import defaultdict
from pathlib import Path
import json
import re

from inventory import BUILD, NS, names, require

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DIRECT = {
    "D_integral", "I_integral", "inversion", "J_eval", "first_terms", "resonance",
    "absent_term", "unbiased_active",
}


def type_log(path):
    text = path.read_text()
    require(not any(s in text for s in ("⋯", "…", "sorryAx", "error:", "warning:")),
            f"Truncated or suspect type log {path}")
    return text


def printed(item, path, by_name):
    source = path.read_text()
    expected = re.findall(r"^#check (\S+)$", source, re.M)
    require(expected == re.findall(r"^#print axioms (\S+)$", source, re.M),
            f"Unpaired signature and axiom checks in {path}")
    log = type_log(BUILD / f"test{item}.txt")
    records = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                         r"does not depend on any axioms)", log, re.M)
    require([n for n, _ in records] == expected and len(set(expected)) == len(expected),
            f"Missing or duplicate output from {path}")
    for n, raw in records:
        actual = {a.strip() for a in raw.split(",") if a.strip()}
        require(actual <= ALLOWED, f"Unexpected axiom for {n} in {path}")
        require(re.search(r"^" + re.escape(n) + r"(?:\.\{|[ :])", log, re.M),
                f"Missing signature for {n}")
        if n.startswith(NS):
            require(by_name[n] == actual, f"Axiom report mismatch for {n}")
        else:
            require(item == "Paper02" and actual == ALLOWED, f"Unexpected input {n}")
    return set(expected)


def full_graph(roots, results, paths, local_edges, by_name):
    """Trace each result across package boundaries, independently of the local walk."""
    rows = [json.loads(line) for line in (BUILD / "graph02b.jsonl").read_text().splitlines()]
    names_by_id = [name for name, _ in rows]
    index = {n: i for i, n in enumerate(names_by_id)}
    require(len(index) == len(rows) and roots <= index.keys(), "Bad full graph inventory")
    graph = [ds for _, ds in rows]
    for i, deps in enumerate(graph):
        require(len(set(deps)) == len(deps) and all(0 <= j < len(graph) for j in deps),
                f"Bad dependencies of {names_by_id[i]}")
    for n in roots:
        local = {names_by_id[i] for i in graph[index[n]]} & roots
        require(local == local_edges[n], f"Direct edges disagree at {n}")

    def closure(seeds):
        found = set()
        todo = [index[n] for n in seeds]
        while todo:
            i = todo.pop()
            if i not in found:
                found.add(i)
                todo.extend(graph[i])
        return {names_by_id[i] for i in found}

    prime_proofs = [
        "MathPapers.VonKochPrimeError.rh_from_prime_sums",
        "MathPapers.LindelofHypothesis.averaged_prime_test",
        "OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.round_statement",
    ]
    analytic_inputs = [
        "MathPapers.VonKochPrimeError.defect_eq",
        "MathPapers.VonKochPrimeError.right_defect",
        "MathPapers.VonKochPrimeError.Single.primitive_wave",
        "MathPapers.VonKochPrimeError.Single.zero_square_mass",
        "PaperLib.LSeries.chebyshev_psi1_explicit_formula",
    ]
    inputs = analytic_inputs + prime_proofs
    reached, conditional = set(), set()
    with (BUILD / "dependencies02b.tsv").open("w") as out:
        print("name", "local", "total", "axioms", *inputs, sep="\t", file=out)
        for n in sorted(results):
            seen = closure([n])
            require(seen & roots == paths[n], f"Transitive graph mismatch at {n}")
            require(seen & ALLOWED == by_name[n], f"Axiom set mismatch at {n}")
            closed = n.startswith(NS + "FromPrimes.")
            for p in prime_proofs:
                require((p in seen) == closed, f"Unexpected dependency status of {p} for {n}")
            reached.update(seen)
            if not closed:
                conditional.update(seen)
            print(n, len(paths[n]), len(seen), ",".join(sorted(by_name[n])),
                  *(int(p in seen) for p in inputs), sep="\t", file=out)
    require(not any(n.startswith("OAI.") for n in conditional), "OpenAI input in core")
    require(set(analytic_inputs) <= conditional, "Missing analytic input")
    require(closure(roots) == set(index), "Extraneous full graph vertex")
    print(f"Full graph has {len(index)} nodes and {sum(map(len, graph))} direct references, "
          f"{len(reached)} nodes in selected proofs and {len(conditional)} in the core")


def name_inventory(file):
    rows = [tuple(json.loads(s)) for s in (BUILD / file).read_text().splitlines()]
    names = set(rows)
    require(all(names) and len(names) == len(rows), f"Invalid declaration names in {file}")
    return names


def check_graph(roots, source, results, by_name):
    edges, paths = defaultdict(set), defaultdict(set)
    for name, table in [("edges", edges), ("paths", paths)]:
        for record in (BUILD / f"{name}02b.tsv").read_text().splitlines():
            a, b = record.split("\t")
            require(a in roots and b in roots and b not in table[a], f"Bad row {record}")
            table[a].add(b)
    require(set(paths) == results, "Wrong result set in graph")
    for result, recorded in paths.items():
        seen = set()
        todo = [result]
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(edges[n])
        require(seen == recorded, f"Path mismatch for {result}")
    full_graph(roots, results, paths, edges, by_name)
    used = set().union(*paths.values())
    require(source <= used, f"Outside selected proofs {source - used}")
    print(f"{sum(map(len, edges.values()))} direct package edges, "
          f"{sum(map(len, paths.values()))} result/declaration pairs, "
          f"{len(used)} package declarations reached from {len(paths)} results")


def check_nanoda(results):
    log = (BUILD / "nanoda.log").read_text()
    expected = {"theorem": results, "axiom": ALLOWED}
    for kind, wanted in expected.items():
        headers = re.findall("^" + kind + r" (\S+)", log, re.M)
        actual = {s.split(".{")[0] for s in headers}
        require(actual == wanted and len(headers) == len(wanted),
                f"Nanoda {kind} inventory mismatch {actual ^ wanted}")
    success = re.findall(r"^Checked ([1-9][0-9]*) declarations with no errors$", log, re.M)
    require(len(success) == 1 and "Export and checker exit codes (0, 0)" in log,
            "Incomplete independent check")
    kernel = name_inventory("kernel02b.jsonl")
    exported = name_inventory("export02b.jsonl")
    require(kernel == exported and len(exported) == int(success[0]),
            f"Kernel/export mismatch ({len(kernel - exported)}, {len(exported - kernel)})")
    print(f"Nanoda checked {success[0]} declarations and printed the "
          f"{len(results)} expected results and {len(ALLOWED)} permitted axioms")


def main():
    roots, source, results = (names(BUILD / f"{n}02b.txt")
                              for n in ("roots", "source", "results"))
    public = {n for n in source if n.startswith(NS)}
    lines = (BUILD / "axioms.tsv").read_text().splitlines()
    by_name = {}
    for line in lines:
        n, *axs = line.split("\t")
        require(n not in by_name and set(axs) <= ALLOWED, f"Invalid audit entry {line}")
        by_name[n] = set(axs)
    require(set(by_name) == roots, "Incomplete kernel axiom inventory")
    require(set().union(*by_name.values()) == ALLOWED, "Unexpected combined axiom set")
    text = type_log(BUILD / "signatures.txt")
    entries = re.findall(r"^@(\S+) : (.+?)(?=\n\n)", text, re.M | re.S)
    types = dict(entries)
    require(set(types) == roots and len(entries) == len(roots), "Incomplete type inventory")
    core = printed("Conditional", BUILD / "Conditional.lean", by_name)
    closed = printed("Paper02", Path("checks/Paper02.lean"), by_name)
    require(core.isdisjoint(closed) and public == core | (closed & roots),
            "Public declaration coverage mismatch")
    expected = results - closed - {NS + n for n in DIRECT}
    require({n for n in results if "RiemannHypothesis →" in types[n]} == expected,
            "The set of results with an explicit RH premise changed")
    require(all("RiemannHypothesis" not in types[n] for n in results - expected),
            "Unexpected RH reference")
    print(f"{len(roots)} logical types and axiom sets, {len(core)} public core declarations, "
          f"{len(closed & roots)} applications, {len(closed - roots)} external inputs")
    print(f"{len(expected)} results with explicit RH, {len(DIRECT)} direct results, "
          f"{len(results & closed)} closed arithmetic applications")
    check_graph(roots, source, results, by_name)
    check_nanoda(results)


if __name__ == "__main__":
    main()
