#!/usr/bin/env python3
"""Check that every public declaration of the library uses only Lean's three
standard axioms (propext, Classical.choice, Quot.sound).

Collects every non-private `theorem`, `lemma`, `def` and `abbrev` declared in
TightnessRing/*.lean (all live in namespace `Stochastic`), runs `#print axioms`
on each through `lake env lean`, and fails if
  * Lean reports an error,
  * a declaration's axioms are not reported, or
  * any declaration depends on an axiom outside the allowed set
    (this catches `sorry`, which shows up as `sorryAx`, and `native_decide`,
    which shows up as `Lean.ofReduceBool`).

Run after `lake build`:  python3 scripts/check_axioms.py
Parser self-test (no Lean needed):  python3 scripts/check_axioms.py --self-test
"""
import pathlib
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMESPACE = "Stochastic"
ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "TightnessRing"

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([^\s:({\[]+)",
    re.MULTILINE,
)


def strip_comments(text):
    """Blank out Lean comments (nested `/- ... -/`, docstrings, `--` lines),
    keeping newlines, so that prose such as a docstring line beginning with
    the word "theorem" is never taken for a declaration."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
            continue
        if depth and two == "-/":
            depth -= 1
            i += 2
            continue
        if not depth and two == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        ch = text[i]
        out.append(ch if (not depth or ch == "\n") else " ")
        i += 1
    return "".join(out)


def declarations():
    names = []
    for path in sorted(SRC.glob("*.lean")):
        for m in DECL.finditer(strip_comments(path.read_text(encoding="utf-8"))):
            names.append(f"{NAMESPACE}.{m.group(1)}")
    # `private` declarations cannot be referenced by name and are skipped by
    # the regex above, which requires the keyword at the start of the line.
    return sorted(set(names))


def parse(output, names):
    """Return (results, problems). results: name -> list of axioms."""
    results, problems = {}, []
    for name in names:
        none_marker = f"'{name}' does not depend on any axioms"
        dep_marker = f"'{name}' depends on axioms:"
        if none_marker in output:
            results[name] = []
            continue
        i = output.find(dep_marker)
        if i < 0:
            problems.append(f"no axiom report for {name}")
            continue
        start = output.find("[", i)
        end = output.find("]", start)
        if start < 0 or end < 0:
            problems.append(f"unreadable axiom report for {name}")
            continue
        axioms = [a.strip() for a in output[start + 1:end].replace("\n", " ").split(",") if a.strip()]
        results[name] = axioms
        bad = [a for a in axioms if a not in ALLOWED]
        if bad:
            problems.append(f"{name} depends on non-standard axioms: {', '.join(bad)}")
    if re.search(r"(^|\s)error[:\s]", output):
        problems.append("Lean reported an error (see output above)")
    return results, problems


def self_test():
    names = ["Stochastic.a", "Stochastic.alt'_isBigOP", "Stochastic.c", "Stochastic.d"]
    out = (
        "x.lean:2:0: info: 'Stochastic.a' depends on axioms: [propext, Classical.choice,\n"
        "  Quot.sound]\n"
        "'Stochastic.alt'_isBigOP' depends on axioms: [propext]\n"
        "'Stochastic.c' does not depend on any axioms\n"
        "'Stochastic.d' depends on axioms: [propext, sorryAx]\n"
    )
    res, probs = parse(out, names)
    assert res["Stochastic.a"] == ["propext", "Classical.choice", "Quot.sound"], res
    assert res["Stochastic.alt'_isBigOP"] == ["propext"], res
    assert res["Stochastic.c"] == [], res
    assert probs == ["Stochastic.d depends on non-standard axioms: sorryAx"], probs
    _, probs = parse(out, names + ["Stochastic.missing"])
    assert "no axiom report for Stochastic.missing" in probs, probs
    _, probs = parse(out + "x.lean:9:0: error: unknown constant\n", names[:3])
    assert probs == ["Lean reported an error (see output above)"], probs
    src = ("/-- docstring\ntheorem this is prose -/\ntheorem real_one : True := trivial\n"
           "/- outer /- nested -/ still comment\nlemma hidden : True := trivial -/\n"
           "-- theorem commented : True\n@[simp] lemma real_two : True := trivial\n")
    found = [m.group(1) for m in DECL.finditer(strip_comments(src))]
    assert found == ["real_one", "real_two"], found
    print("self-test passed")


def main():
    if "--self-test" in sys.argv:
        self_test()
        return 0
    names = declarations()
    if not names:
        print("no declarations found", file=sys.stderr)
        return 1
    body = "import TightnessRing\n\n" + "".join(f"#print axioms {n}\n" for n in names)
    with tempfile.TemporaryDirectory() as tmp:
        f = pathlib.Path(tmp) / "CheckAxioms.lean"
        f.write_text(body, encoding="utf-8")
        proc = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT,
                              capture_output=True, text=True)
    output = proc.stdout + proc.stderr
    print(output)
    results, problems = parse(output, names)
    if proc.returncode != 0:
        problems.append(f"lake env lean exited with code {proc.returncode}")
    used = sorted({a for axioms in results.values() for a in axioms})
    print(f"Checked {len(results)} of {len(names)} declarations; axioms used: {', '.join(used) or 'none'}")
    if problems:
        print("FAILED:\n  " + "\n  ".join(problems), file=sys.stderr)
        return 1
    print("OK: every public declaration uses only propext, Classical.choice, Quot.sound")
    return 0


if __name__ == "__main__":
    sys.exit(main())
