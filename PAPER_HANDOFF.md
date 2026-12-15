# Paper Handoff Dossier — Paper 4 (Asymptotic Multi-Qubit Magic, Pauli-Slicing Renormalization & Structural Barriers)

> **Purpose:** Clean handoff guide for writing the standalone asymptotic theory manuscript (`paper/main.tex` / `paper/main.pdf`) and curating reproducible `scripts/` for this cleanly decoupled repository (`AsymptoticMagic`, 10 Lean modules, ~13.5k lines including root module and `Audit.lean`, **91 / 91** audited general-$n$/$m$ theorems; `Challenge.lean` / `comparator.json` add 40 headline theorems for the Palomar comparator).
>
> **Status note (superseding older drafts):** `paper/main.tex` is the authoritative statement of all results and of their Tier labels; where this dossier and the manuscript differ, the manuscript (and, for formal statements, `Challenge.lean` / `Audit.lean`) governs.
>
> **Full Research Context:** Read [`ASYMPTOTIC_THEORY_NOTES.md`](ASYMPTOTIC_THEORY_NOTES.md) (tracked in repo root) AND [`idea/PAPER_HANDOFF_AND_IDEAS.md`](idea/PAPER_HANDOFF_AND_IDEAS.md) (local copy in gitignored `idea/`, alongside all `idea/stage12..18_*.c` scripts!).

---

## 1. Position in the Author's E28 Quartet

This repository is **Paper 4** in the Open Quantum Problem E28 series by **Zhaoting Ye** (Independent Researcher; ORCID `0009-0006-8457-0482`; email `lingyenbird@qq.com`):

1. **Already published — Paper 1 (`two-qubit-maximal-magic`)**: Zenodo `10.5281/zenodo.24565157`, Palomar `PALOMAR-2026-11-27-000019 v1` (`n = 2`, all $\alpha \ge 2$, 480 maximizers, 192/288 concurrence).
2. **Already published — Paper 2 (`multi-qubit-mub-nonexistence`)**: Zenodo `10.5281/zenodo.24566133`, Palomar `PALOMAR-2026-11-27-000023 v1` ($n \ge 3$ Alltop & unrestricted Pauli-MUB non-existence, spike family).
3. **Companion repository — Paper 3 (`four-qubit-contextuality-magic`)**: Unconditional $F_4 > 31/16$, exact $\mathrm{CD}(\mathcal{Q}^-(7,2)) = 315$ & $\mathrm{CD}(W(7,2)) = 1575$, all-$n \ge 4$ lift $\rho_n \ge 5/17$, plus GNW $t=8$ calibration appendix for $F_2^* = 7/4$.
4. **THIS REPOSITORY — Paper 4 (`asymptotic-multiqubit-magic`)**: General-$n$ asymptotic contextuality scaling, twin-star complex/real Pauli-SIC classifications, polynomial/LP/Clifford-PPT structural barriers, Pauli-slicing renormalization with explicit finite-dimensional lower bounds converging to $\frac{17}{8} > 2$ for Clifford-real or stabilizer-sliced pairs (strictly $> 2$ for $m \ge 4$), and harmonic-analysis open conjectures.

---

## 2. Critical Guardrails for Manuscript & Reproducibility

1. **Strict Tier A / Tier B / Tier C Firewall** (see `idea/PAPER_HANDOFF_AND_IDEAS.md` §1 for exact breakdown):
   - **Tier A (91 / 91 Lean-verified in `Audit.lean`)**: Clearly labeled as machine-checked in Lean 4 (`AsymptoticMagic`).
   - **Tier B (complete paper proofs, not in Lean)**: $m=2$ stabilizer-free $C=0$ rigidity, $m=2k+1\ge 5$ bent $C=0$ family & phase-lock, exact $t=8$ witnesses (roots $64$ and $52+2\sqrt{574}$), identification of the Lean closed form `c2Coeff` with the true $d^{-2}$ coefficient, explicit $m = 4$ real Pauli-SIC witness, the diagonalized $4(1-\gamma^2)^2$ refinement of Theorem 5.8, the rank-2 arrowhead Theorem 5.9, and Meta-Obstructions #11–#14. Label honestly as analytic proofs in the manuscript (not in `Audit.lean`).
   - **Tier C (empirical / conjectural)**: All numerical minima tables ($F_n^*$, $\mathcal{J}_m^*$, $\mathcal{J}_{\mathbb{Z}_D}^*$, Singer torus, $\Lambda$-disjointness, $\beta_m^*$), the Monte Carlo scaling $d_0(4m,2m)=\Theta(2^{4m})$, and the 3 open conjectures.
   - **DO NOT MISQUOTE Theorem 5.8** (formerly numbered 18.1 in the research notes): In Lean (`twoState_indefiniteSpread_ge`), the matrix-free proof gives numerator $4(1-\gamma^2)^3$, whereas the diagonalized prose proof gives $4(1-\gamma^2)^2$ (same limit $1$). State the exact version(s) clearly so there is zero divergence if later submitted to Palomar Registry!
2. **Promote Cited Numerical Scripts into Tracked `scripts/`**:
   - `idea/` is in `.gitignore`. For every numerical table included in `paper/main.tex`, copy the exact corresponding `idea/stage*.c` source file(s) into a tracked `scripts/` folder and verify they compile cleanly with `gcc -O3 ... -lm` and reproduce every table entry.
3. **Live Citation Verification & Publishing Target**:
   - Target publishing pipeline: **GitHub + Zenodo DOI + Open Quantum Problems E28 + Palomar Registry** (no traditional journal/arXiv submission planned).
   - Keep prose sober and transparent (include Author & AI Transparency Statement crediting Zhaoting Ye as author and disclosing `Gemini 4 Neon` & `Claude Opus 5.5` in `Google Antigravity`).
   - Verify EVERY bibliography entry (Lieb 1990, Haagerup/Björck cyclic $p$-roots, Tao 2005 Chebotarev uncertainty, Gross–Nezami–Walter, Bu–Gu–Jaffe, Liu–Low–Yin DOI `10.1088/2058-9565/ae3028`, Damski et al. `arXiv:2603.15550` with `Diego Ponterio`, etc.) live against Crossref/arXiv before finalizing `references.bib`!
   - Recommended Palomar `classification.arxiv`: `["quant-ph", "math-ph", "math.CO", "math.CA"]`.
4. **Low-Memory Build Safety (15 GB RAM WSL2)**:
   - Always compile single modules sequentially with `python3 idea/safe_build_ordered.py <Module>` (`taskset -c 0,1`, 8000 MB PGID RSS cap) and audit with `lake env lean -M 8192 -j 1 Audit.lean`.
   - Lean 4.36 `module` migration and the Palomar files (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`) are complete; theorem/equation numbers quoted in `Challenge.lean` docstrings (Theorems 3.1–3.3, 4.3, 4.5, 5.1, 5.2, 5.4, 5.8; eq. (5.20)) must stay in sync with `paper/main.tex`.

---

## 3. Clean Decoupled Module Layout (`AsymptoticMagic/`)

1. `Basic.lean` — $\mathbb{F}_2^n$, dot product, characters, Walsh–Hadamard inversion
2. `GaussianInt.lean` — Minimal `GI := GaussianInt` and `giToComplex : GI →+* ℂ`
3. `PauliGroup.lean` — Matrix-free $n$-qubit Pauli operators, completeness, purity, `pauliMoment4`
4. `GeneralLowerBound.lean` — Matrix-free Hermitian/trace algebra, Welch & Kramers bounds, `signCubeSum`
5. `ContextualityDefs.lean` — Minimal decoupled `gammaBit`, `gammaSgn`, `IsSignAssign`, `frustPairs`, `nzPts`, `Qminus`, and `signCubeSum_eq_frustPairs_all`
6. `AsymptoticContextuality.lean` — 14 audited theorems
7. `AsymptoticBarriers.lean` — 21 audited theorems
8. `AsymptoticChar2Theory.lean` — 26 audited theorems
9. `AsymptoticPauliSlicing.lean` — 16 audited theorems
10. `AsymptoticSubspaceAndRealSIC.lean` — 14 audited theorems
