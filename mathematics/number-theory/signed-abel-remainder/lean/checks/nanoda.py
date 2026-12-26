"""Send all package declarations and their dependencies to the independent checker."""

import json
from pathlib import Path
import subprocess as sp

from inventory import BUILD, ROOT, names, require


def copy_export(stream, sink):
    """Preserve the exporter stream byte for byte and decode its declaration names."""
    table = {0: ()}
    declared = set()
    for line in stream:
        sink.write(line)
        # Expressions and universe levels carry no declarations in lean4export 3.1.
        if b'"ie":' in line or b'"il":' in line:
            continue
        row = json.loads(line)
        if "in" in row:
            i = row["in"]
            require(i not in table, f"Repeated name index {i}")
            if "str" in row:
                part = row["str"]
                table[i] = (*table[part["pre"]], part["str"])
            else:
                part = row["num"]
                table[i] = (*table[part["pre"]], part["i"])
            continue
        key, = row
        if key == "meta":
            require(row[key]["format"]["version"] == "3.1.0", "Unknown export format")
            continue
        if key == "inductive":
            records = [d for section in ("types", "ctors", "recs") for d in row[key][section]]
        else:
            require(key in {"def", "thm", "axiom", "quot", "opaque"}, f"Unknown record {key}")
            records = [row[key]]
        for d in records:
            name = table[d["name"]]
            require(name not in declared, f"Duplicate exported declaration {name}")
            declared.add(name)
    return declared


tools = Path(sp.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
roots = sorted(names(BUILD / "roots02b.txt"))
focus = sorted(names(BUILD / "results02b.txt"))
require(set(focus) <= set(roots), "Missing result in the export")
base = BUILD / "packages/VonKochPrimeError/02-von-koch-prime-error/lean/checks"
conf = json.loads((base / "Nanoda.json").read_text())
conf["pp_declars"] = focus
require(set(conf["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
        and conf["unpermitted_axiom_hard_error"] and conf["use_stdin"],
        "Unexpected Nanoda configuration")
out = BUILD / "nanoda02b.json"
out.write_text(json.dumps(conf, indent=2))
print(f"Exporting {len(roots)} logical roots, printing {len(focus)} results", flush=True)
with sp.Popen([tools / "leanexport", ROOT, "--", *roots], stdout=sp.PIPE) as export:
    with sp.Popen([tools / "nanoda_bin", out], stdin=sp.PIPE) as checker:
        with export.stdout, checker.stdin:
            exported = copy_export(export.stdout, checker.stdin)
        status = (export.wait(), checker.wait())
        print("Export and checker exit codes", status)
        require(status == (0, 0), "Independent check failed")

with (BUILD / "export02b.jsonl").open("w") as file:
    for name in sorted(json.dumps(n, ensure_ascii=False, separators=(",", ":")) for n in exported):
        file.write(name + "\n")
print(f"Stream contained {len(exported)} distinct declarations")
