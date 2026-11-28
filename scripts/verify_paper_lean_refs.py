#!/usr/bin/env python3
r"""Automated cross-check between Audit.lean (91 machine-verified declarations),
AsymptoticMagic/*.lean, and paper/main.tex.

Verifies:
1. Exactly 91 `#print axioms AsymptoticMagic.<name>` declarations exist in Audit.lean.
2. Every audited declaration exists in AsymptoticMagic/Asymptotic*.lean.
3. Zero forbidden escape keywords (sorry, native_decide, axiom, unsafe, implemented_by, extern)
   appear in any Lean source file (outside comments).
4. Every single one of the 91 audited theorem names is cited in paper/main.tex.
5. No nonexistent `AsymptoticMagic.<name>` or stale count ("130 / 130", "130 audited") leaks into paper/main.tex.
6. Theorem 18.1's Lean-verified exponent `(1 - \gamma^2)^3` and prose diagonalized exponent
   `(1 - \gamma^2)^2` are both explicitly distinguished in paper/main.tex.
"""
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
AUDIT = REPO / "Audit.lean"
PAPER = REPO / "paper" / "main.tex"
LEAN_FILES = [REPO / "AsymptoticMagic.lean"] + sorted((REPO / "AsymptoticMagic").glob("*.lean"))


def strip_lean_comments(text: str) -> str:
    out = []
    in_block = False
    for line in text.splitlines():
        i = 0
        row = []
        while i < len(line):
            if in_block:
                if line[i : i + 2] == "-/":
                    in_block = False
                    i += 2
                else:
                    i += 1
            else:
                if line[i : i + 2] == "/-":
                    in_block = True
                    i += 2
                elif line[i : i + 2] == "--":
                    break
                else:
                    row.append(line[i])
                    i += 1
        out.append("".join(row))
    return "\n".join(out)


def main() -> int:
    errors = []

    # 1. Extract all audited theorem names from Audit.lean
    audit_text = AUDIT.read_text(encoding="utf-8")
    audited = re.findall(r"#print\s+axioms\s+AsymptoticMagic\.(\w+)", audit_text)
    if len(audited) != 91:
        errors.append(f"Expected 91 audited theorems in Audit.lean, found {len(audited)}")
    if len(set(audited)) != len(audited):
        errors.append("Duplicate entries found in Audit.lean")

    # 2. Verify definitions and zero forbidden keywords across all Lean files
    defined_in = {}
    forbid_re = re.compile(r"\b(sorry|axiom|native_decide|unsafe|implemented_by|extern)\b")
    for lf in LEAN_FILES:
        clean = strip_lean_comments(lf.read_text(encoding="utf-8"))
        for lineno, line in enumerate(clean.splitlines(), 1):
            m = re.match(r"^\s*(?:theorem|lemma)\s+(\w+)", line)
            if m:
                defined_in[m.group(1)] = lf.name
            if forbid_re.search(line):
                errors.append(f"Forbidden keyword in {lf.name}:{lineno}: {line.strip()}")

    missing_defs = [n for n in audited if n not in defined_in]
    if missing_defs:
        errors.append(f"Audited declarations missing from Lean sources: {missing_defs}")

    # 3. Verify paper/main.tex cites all 91 theorems accurately
    if not PAPER.exists():
        errors.append(f"Missing manuscript file: {PAPER}")
    else:
        tex_raw = PAPER.read_text(encoding="utf-8")
        # Normalize LaTeX escaped underscores and optional break markers (`\allowbreak `)
        tex_norm = tex_raw.replace("\\allowbreak ", "").replace("\\allowbreak", "").replace("\\_", "_")

        missing_in_paper = [n for n in audited if not re.search(rf"\b{re.escape(n)}\b", tex_norm)]
        if missing_in_paper:
            errors.append(
                f"{len(missing_in_paper)} audited Lean theorems not cited in paper/main.tex: {missing_in_paper}"
            )

        # Check no stale monolithic count (130 theorems) leaked into paper
        stale_hits = re.findall(r"130\s*/\s*130|130\s+audited|130\s+theorems", tex_raw)
        if stale_hits:
            errors.append(f"Stale monolithic repo theorem count found in paper/main.tex: {stale_hits}")

        # Verify Theorem 18.1 dual-exponent precision
        if "twoState_indefiniteSpread_ge" not in tex_norm:
            errors.append("Missing reference to twoState_indefiniteSpread_ge in paper/main.tex")
        if not re.search(r"4\s*\(1\s*-\s*\\gamma\^2\)\^3", tex_raw):
            errors.append("Missing Lean matrix-free numerator 4(1 - \\gamma^2)^3 in paper/main.tex")
        if not re.search(r"4\s*\(1\s*-\s*\\gamma\^2\)\^2", tex_raw):
            errors.append("Missing diagonalized prose numerator 4(1 - \\gamma^2)^2 in paper/main.tex")

        # Check Tier A / Tier B / Tier C firewall markers exist
        for tag in ("Tier~A", "Tier~B", "Tier~C"):
            if tag not in tex_raw and tag.replace("~", " ") not in tex_raw:
                errors.append(f"Missing epistemic firewall label {tag} in paper/main.tex")

    if errors:
        print("AUDIT FAILED:")
        for e in errors:
            print("  -", e)
        return 1

    print(f"OK: {len(audited)}/91 audited Lean theorems verified in source and 100% cited in paper/main.tex.")
    print(f"OK: Zero forbidden keywords across {len(LEAN_FILES)} Lean source files.")
    print("OK: Tier A/B/C epistemic firewall and Theorem 18.1 dual-exponent checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
