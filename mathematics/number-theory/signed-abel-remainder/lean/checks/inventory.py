"""Index explicit source declarations and check the pinned package layout."""

import json
from pathlib import Path
import re
import subprocess

ROOT = "SignedAbelRemainder"
NS = "MathPapers.SignedAbel."
BUILD = Path(".lake")
PINS = {
    "VonKochPrimeError": ("https://github.com/phense/published-papers.git",
                          "36276967fa29b4339d96ed1c6cc76cd13a48bd5f",
                          "02-von-koch-prime-error/lean"),
    "LindelofHypothesis": ("https://github.com/phense/published-papers.git",
                            "30e956de5b79f0dc84ad4dcfb60275b1e37c311b",
                            "01-lindelof-hypothesis/lean"),
    "FormalPapers": ("https://github.com/google-deepmind/formal-papers.git",
                     "5db6070952aefa02768874818dcfe51087ffacb2", None),
}
DECL = re.compile(
    r"^(?:@\[[^]]+\] )?(private )?(?:scoped )?(?:noncomputable )?"
    r"(?:theorem|lemma|def|structure|class|inductive|abbrev|instance) ([^\s(:{]+)"
)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def names(path):
    data = path.read_text().splitlines()
    require(len(set(data)) == len(data) and all(data), f"Invalid names in {path}")
    return set(data)


def write_names(file, decls):
    (BUILD / file).write_text("".join(f"{n}\n" for n in sorted(decls)))


def inventory():
    manifest = json.loads(Path("lake-manifest.json").read_text())
    require(manifest["name"] == ROOT, "Wrong package name")
    packages = {p["name"]: p for p in manifest["packages"]}
    for name, p in packages.items():
        require(p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"]),
                f"Unpinned package {name}")
        require(p["url"].startswith("https://"), f"Nonportable dependency {name}")
        package = BUILD / "packages" / name.strip("«»")
        revision = subprocess.check_output(
            ["git", "-C", str(package), "rev-parse", "HEAD"], text=True).strip()
        require(revision == p["rev"], f"Wrong checkout {name} at {revision}")
    for name, pin in PINS.items():
        p = packages[name]
        require((p["url"], p["rev"], p.get("subDir")) == pin, f"Wrong pin for {name}")

    public, helpers = set(), set()
    for path in [Path(ROOT + ".lean"), *sorted(Path(ROOT).rglob("*.lean"))]:
        ns = []
        text = path.read_text()
        require(not re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe|partial)\b", text),
                f"Disallowed source form in {path}")
        for line in text.splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end ") and ns and line.split()[1] == ns[-1]:
                ns.pop()
            m = DECL.match(line)
            if not m:
                continue
            name = ".".join([*ns, m[2]])
            require(name.startswith(NS), f"Outside package namespace {name}")
            if m[1]:
                module = ".".join(path.with_suffix("").parts)
                name = f"_private.{module}.0.{name}"
            target = helpers if m[1] else public
            require(name not in target, f"Duplicate declaration {name}")
            target.add(name)
    results = [NS + s for s in Path("checks/Results.txt").read_text().splitlines()
               if s and not s.startswith("#")]
    require(len(set(results)) == len(results), "Duplicate result name")
    require(set(results) <= public, f"Missing results {set(results) - public}")
    require({n for n in public if n.startswith(NS + "FromPrimes.")} <= set(results),
            "Missing arithmetic result")
    require((public | helpers) <= names(BUILD / "roots02b.txt"),
            f"Missing exported source names {(public | helpers) - names(BUILD / 'roots02b.txt')}")
    write_names("source02b.txt", public | helpers)
    write_names("results02b.txt", results)
    lines = ["import SignedAbelRemainder.Core", "set_option pp.privateNames true",
             "set_option pp.maxSteps 10000000", "set_option pp.deepTerms true"]
    for n in sorted(public):
        if not n.startswith(NS + "FromPrimes."):
            lines.extend([f"#check {n}", f"#print axioms {n}"])
    (BUILD / "Conditional.lean").write_text("\n".join(lines) + "\n")
    print(f"{len(packages)} pinned Git packages, {len(public)} public declarations, "
          f"{len(helpers)} private helpers, {len(results)} results")


if __name__ == "__main__":
    inventory()
