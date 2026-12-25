"""Apply OAI's Lean 4.34.1 fixes to the four libraries in the splitting proof.

Run after Lake has fetched the locked packages. The patches come from the
pinned Git object, independently of any changes to OAI's working tree.
"""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
LIBRARIES = ("AINTLIB", "ClassFieldTheory", "PrimeNumberTheoremAnd", "rellich-kondrachov")


def prepare():
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    versions = {pkg["name"].strip("«»"): pkg["rev"] for pkg in lock["packages"]}
    packages = ROOT / lock["packagesDir"]
    for name in ("OAI", *LIBRARIES):
        repo = packages / name
        if not (repo / ".git").is_dir() or repo.resolve() != repo:
            raise SystemExit(f"Expected a private Lake checkout at {repo}")
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True)
        if actual.strip() != versions[name]:
            raise SystemExit(f"{name} does not match lake-manifest.json")

    for name in LIBRARIES:
        file = f"HEAD:lean/patches/{name}-lean4341.patch"
        patch = subprocess.check_output(["git", "show", file], cwd=packages / "OAI")
        repo = packages / name
        reverse = ["git", "apply", "--check", "--reverse"]
        if subprocess.run(reverse, input=patch, cwd=repo, stderr=subprocess.PIPE).returncode == 0:
            print(f"{name} already patched")
            continue
        if subprocess.check_output(["git", "status", "--porcelain"], cwd=repo):
            raise SystemExit(f"Found local changes in {repo}")
        subprocess.run(["git", "apply", "--whitespace=nowarn"], input=patch, cwd=repo, check=True)
        subprocess.run(reverse, input=patch, cwd=repo, check=True)
        print(f"Patched {name}")


if __name__ == "__main__":
    prepare()
