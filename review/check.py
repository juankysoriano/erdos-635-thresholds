"""Audit definitions, hashes and Lean negative controls.

Run from the root of the repository after 'lake build'. Supply the
pinned Formal Conjectures file for a source comparison. No network use.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile


root = Path(__file__).resolve().parents[1]
UPSTREAM = "4d3e926f9957777b9dff2634656f472ce7b708b8610eed55fed75c7653e186c8"


def need(ok, what):
    if not ok:
        raise RuntimeError(what)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare(path):
    need(digest(path) == UPSTREAM, "upstream source digest")
    ref = path.read_text(encoding="utf-8")
    local = (root / "lean/Core635.lean").read_text(encoding="utf-8")

    def get(text, name):
        start = text.index("def " + name + " ")
        paragraph = text[start:].split("\n\n", 1)[0]
        return "".join(paragraph.replace("IsAdmissible", "Admissible")
                       .replace("Finset.Icc", "Icc").split())
    for name in ("IsAdmissible", "maxCard"):
        need(get(ref,name) == get(local,name.replace("IsAdmissible","Admissible")), name)
    print("Both definitions match the pinned Formal Conjectures source")


def audit():
    for path in sorted((root / "lean").glob("*.lean")):
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|run_tac|implemented_by)\b",
                           path.read_text(encoding="utf-8")), f"inspect {path.name}")
    result = subprocess.run(["lake", "env", "lean", "lean/Audit.lean"], cwd=root,
                            check=True, stdout=subprocess.PIPE, text=True)
    lines = [s for s in result.stdout.splitlines() if "depends on axioms" in s]
    names = {"closed_form","threshold_identity","split_free","outside_bound","sharp_example"}
    expected = {f"'Thresholds.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in names}
    need(set(lines)==expected and len(lines)==len(names), result.stdout)
    print(result.stdout.strip())

    sample = """import ExactRange
open Thresholds
example : maxCard 90 512 = 363 := by
  rw [closed_form (by decide) (by decide)]
  decide
example : maxCard 8 40 = 28 := by
  rw [closed_form (by decide) (by decide)]
  decide
"""
    # Compile a positive file first. For each false file require the
    # specific 'decide' diagnostic, so a broken environment cannot pass.
    with tempfile.TemporaryDirectory() as temp:
        probe = Path(temp) / "Probe.lean"
        for old, new in (("363", "363"), ("363","364"), ("28","29")):
            probe.write_text(sample.replace("= " + old, "= " + new), encoding="utf-8")
            check = subprocess.run(["lake", "env", "lean", str(probe)], cwd=root,
                                   text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT)
            if old == new:
                need(check.returncode == 0, check.stdout)
                print("Correct boundary values accepted in Lean")
            else:
                need(check.returncode != 0 and "is false" in check.stdout and
                     "decide" in check.stdout and "= " + new in check.stdout,
                     f"expected rejection of {new}\n{check.stdout}")
                print(f"Incorrect maximum {new} rejected as false by Lean")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream",type=Path)
    parser.add_argument("--only-compare", action="store_true")
    args = parser.parse_args()
    if args.upstream:
        compare(args.upstream)
    if args.only_compare and not args.upstream:
        parser.error("--only-compare needs --upstream")
    if not args.only_compare:
        audit()
