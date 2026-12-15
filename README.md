# Asymptotic Multi-Qubit Magic, Structural Barriers to Welch-Bound Saturation, and Pauli-Slicing Renormalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24650668.svg)](https://doi.org/10.5281/zenodo.24650668)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0%20%2B%20Mathlib4-blue)](lean-toolchain)
[![Audit](https://img.shields.io/badge/Audit-91%2F91%20Pure%20Kernel%20(0%20sorry)-brightgreen)](Audit.lean)

**Author:** Zhaoting Ye (Independent Researcher, ORCID [`0009-0006-8457-0482`](https://orcid.org/0009-0006-8457-0482), `lingyenbird@qq.com`)  
**Archival DOI (Zenodo):** [`10.5281/zenodo.24650668`](https://doi.org/10.5281/zenodo.24650668) (concept DOI; `v1.0`: [`10.5281/zenodo.24650669`](https://doi.org/10.5281/zenodo.24650669))  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib))  
**Series:** **Paper 4** in the [Open Quantum Problem E28](https://openquantumproblems.com/p/E28) Quartet

This repository provides a standalone, pure-kernel **Lean 4** (`v4.36.0` + Mathlib4) library (`AsymptoticMagic`, **10 decoupled general-$n$/$m$ modules + root + `Audit.lean`**, **13,520 lines**, **91 / 91** audited declarations, zero `sorry`, zero `native_decide`, standard foundational axioms `[propext, Classical.choice, Quot.sound]` only), the complete academic manuscript [`paper/main.pdf`](paper/main.pdf), and **21 deterministic, zero-external-dependency C programs** plus **2 Python 3 verification utilities** in [`scripts/`](scripts/README.md) reproducing every numerical table and cross-reference in the manuscript verbatim. In addition, the trusted statement file [`Challenge.lean`](Challenge.lean) restates **40 headline Tier A theorems** with Mathlib-only definitions, and [`comparator.json`](comparator.json) configures the Palomar `lake comparator` (nanoda enabled) to check that [`Solution.lean`](Solution.lean) proves exactly these statements using only `propext`, `Quot.sound`, and `Classical.choice`.

---

## Position in the Open Quantum Problem E28 Quartet

| Paper | Repository / Archive | Audited Lean 4 | Scope | Headline Results |
| :--- | :--- | ---: | :--- | :--- |
| **Paper 1** | [`two-qubit-maximal-magic`](https://github.com/LingyeNBird/two-qubit-maximal-magic) (Zenodo `10.5281/zenodo.24565157`, Palomar `PALOMAR-2026-11-27-000019 v1`) | 32 | $n = 2$, $\alpha \ge 2$ | Exact $F_2^* = 7/4$, unique $480$-state Clifford orbit, $192/288$ concurrence split |
| **Paper 2** | [`multi-qubit-mub-nonexistence`](https://github.com/LingyeNBird/multi-qubit-mub-nonexistence) (Zenodo `10.5281/zenodo.24566133`, Palomar `PALOMAR-2026-11-27-000023 v1`) | 10 | All $n \ge 3$ | No Alltop phases or Pauli-MUB fiducials; $F_n^{\mathrm{phase}} > 2 - 2^{-n}$ |
| **Paper 3** | [`four-qubit-contextuality-magic`](https://github.com/LingyeNBird/four-qubit-contextuality-magic) (companion work) | 28 | $n = 4$ & lift | Unconditional $F_4 > 31/16$; $\mathrm{CD}(\mathcal{Q}^-(7,2)) = 315$, $\mathrm{CD}(W(7,2)) = 1575$; $\rho_n \ge 5/17$ |
| **Paper 4 (this repo)** | **[`asymptotic-multiqubit-magic`](https://github.com/LingyeNBird/asymptotic-multiqubit-magic)** (Zenodo [`10.5281/zenodo.24650668`](https://doi.org/10.5281/zenodo.24650668)) | **91** | **General $n, m$** | $\Theta(2^{-n/2})$ scaling, twin-star SICs, $R_{4m}$-PPT ceiling, $\frac{17}{8} > 2$ slicing gaps, 14-barrier atlas |

---

## Strict Three-Tier Epistemic Firewall

Both the manuscript and this repository enforce a strict three-tier separation:

- **Tier A — Machine-Verified in Lean 4 (91 / 91 declarations in [`Audit.lean`](Audit.lean)):**
  1. **Asymptotic Pauli Contextuality Scaling (`AsymptoticContextuality.lean`, 14 audited):** Two-sided scaling $\frac{1}{7} 2^{-n/2} \le 1 - 2\rho_n^* \le \frac{2\sqrt{2^n+1}}{2^n+2}$ on $W(2n-1,2)$ via finite $\mathbb{Z}_4$-phase central-binomial averaging (upper bound for $n \ge 2$, lower bound for $n \ge 4$), matching spectral upper bound on every elliptic quadric $\mathcal{Q}^-(2n-1,2)$ ($n \ge 3$), all-$n \ge 2$ `spike` frustration $\frac{9(d-2)}{(d+1)(d+2)} = \Theta(2^{-n})$ on $W(2n-1,2)$ under Lean's $\bmod\,2$ Pauli phase convention (suboptimal for $n \ge 12$; gauge-transported by $\eta(a,b)=(-1)^{\lfloor |a\wedge b|/2\rfloor}$ in the tensor-product $\bmod\,4$ convention), and the forward matrix-free Rayleigh cubic barrier (`matTr_cube_ge_of_rayleigh`, `signCubeSum_ge_of_L1`).
  2. **Double Equivalence, Twin-Star Pauli-SIC Exclusion & LP / Arithmetic Barriers (`AsymptoticBarriers.lean`, 21 audited):** Quantitative ingredients (`pauliMoment4_ge_of_contextuality_const`, `pauliAlpha_ge_of_pauliMoment4`, `exists_unit_state_pauliAlpha_ge_of_frustPairs`, the latter giving $\alpha_n(\psi) \ge \sqrt{\frac{d-1}{d}}\frac{d+2}{2\sqrt{d(d+1)}}c_n(\sigma)$ with prefactor tending to $1/2$) combined with the two finite-dimensional Rayleigh cubic inequalities (`matTr_cube_ge_of_rayleigh`, `signCubeSum_ge_of_L1`, proved in `AsymptoticContextuality.lean` and included in `Audit.lean`), from which the manuscript deduces in prose the limiting chain $\liminf F_n^* = 2 \Rightarrow \limsup \alpha_n^* = 1 \Leftrightarrow \limsup c_n^* = 2$ (the chain itself is not a Lean declaration); elementary three-line cubic-trace proof independently establishing Godsil–Roy's (2009) Complex Pauli-SIC non-existence ($n \ge 2, n \neq 3$) alongside the universal real-state lower bound $\frac{3D}{D+2}$ and Real Pauli-SIC exclusion theorem ($m \ge 2, m \neq 4$, in `AsymptoticSubspaceAndRealSIC.lean`; strict inequality holds for every real unit state at every $m \ge 2, m \neq 4$, while attainability at $m \in \{1, 4\}$ is outside `Challenge.lean` and is exhibited by explicit states in the manuscript, Tier B), both exclusions reducing to the Diophantine equation $2^k + 1 = s^2$; sign-blind LP barrier (`qSIC_*`) over the normalized squared Pauli expectation distribution $p(r) = c_r(\psi)^2/d$ showing `q_SIC` attains Welch while satisfying nonnegativity, normalization, $q(0) = 1/d$, symplectic WHT self-duality, and $\widehat{q^k} \ge 0$ ($\forall k \ge 0$); Gaussian-integer congruence $(S(\sigma)+I)/2 \in M_d(\mathbb{Z}[i])$ ($n \ge 2$) and the finite-dimensional IPR estimate $(I_2(\psi) - \frac{2d}{d+1})^2 \le (d-1)(F_n(\psi) - \frac{2d}{d+1})$ (giving $I_2(\psi) \to 2$ for Welch surplus $o(1/d)$).
  3. **Characteristic-2 Gowers-$U^3$ Anatomy & $R_{4m}$-PPT Algebraic Core (`AsymptoticChar2Theory.lean`, 26 audited):** $E_{\mathrm{amp}} + E_K + E_H$ surplus decomposition, single-coset Welch lower bound $S_{\mathrm{indiv,Re}} \ge \frac{2d(d-17)}{(d+1)^2}$ for any unit state with zero-shift probability autocorrelation $r_0 = \frac{2}{d+1}$ (whose lower bound tends to $2$ as $n \to \infty$), complex-symmetric $\Sigma = |\psi\rangle\langle\psi^*|$ Parseval duality and Takagi bound, exact quartic trace sandwich $(\alpha_n^*)^4 \le \max_\sigma \mathrm{Tr}(S(\sigma)^4)/T_2^2 \le (\alpha_n^*)^2$, Fermat two-squares $\mathbb{Z}_4$-rigidity, $q = 2$ Chu–Vandermonde telescoping, $O^\varepsilon(2s,2)$ bidiagonal recurrence, universal stabilizer ratio, and permanent $t \ge 16$ positivity of the exact $d^{-2}$ coefficient (`c2_cancellation_pos_ge_16`, proving positivity of the closed form `c2Coeff m r` $= C_2^{\mathrm{exact}}(4m, 2r)$ for all $m \ge 4$ and $1 \le r \le 2m-1$, with exact Arf term $2^{4m-3} - \varepsilon 2^{2m-2}$ for both $\varepsilon = (-1)^{m+r} \in \{\pm 1\}$; the identification of this closed form with the true $d^{-2}$ coefficient is Tier B).
  4. **Pauli-Slicing Renormalization & $\frac{17}{8} > 2$ Constant-Gap Limits for Structured Slices (`AsymptoticPauliSlicing.lean`, 16 audited; `AsymptoticSubspaceAndRealSIC.lean`, 14 audited):** Exact $k = 1$ positive-definite $Z_0$-slicing identity, explicit elementary Clifford conjugation to $Z_0$, existential lower-bound reduction $\forall \psi,\,\exists \varphi_0,\varphi_1,\; (1 - (2^{m+1}+1)^{-1/2})^4 \mathcal{J}_m(\varphi_0, \varphi_1) \le F_{m+1}(\psi)$, exact complex-symmetric self-duality of $G_m$ and $\mathcal{J}_m$, hyperplane and quadric partitions proving explicit finite-dimensional lower bounds ($m \ge 2$) converging to $\frac{17}{8} = 2.125 > 2$ as $m \to \infty$ (and strictly $> 2$ for all $m \ge 4$) whenever at least one unit slice has unit complex-symmetric Pauli weight ($\exists p, w_p = 1$, i.e., is Clifford-real) or possesses a non-identity Pauli stabilizer ($\exists q \neq 0, c_q^2 = 1$), together with the quantitative additive-subgroup concentration bound $\mathcal{J}_m \ge 2 + \frac{S_H^2}{2(K-1)} - \frac{1+S_H}{D}$ for every additive subgroup $H \subseteq \mathbb{F}_2^{2m}$ with $1 < K = |H| < D^2$, where $D = 2^m$ and $S_H = \frac{1}{2}\sum_{q \in H \setminus \{0\}}(c_q(\varphi_1)^2 + c_q(\varphi_2)^2)$ (and $2 + \frac{K-1}{8} - \frac{K}{D}$ when either slice is stabilized by all of $H$), self-dual twisted autocorrelation Identities I & II, and the matrix-free indefinite $(1,1)$-spread reduction (`twoState_indefiniteSpread_ge`, numerator $4(1-\gamma^2)^3$, paired with `twoState_indefiniteSpread_le_of_bulkFloor` under the all-distinct-pairs bulk-eigenvalue floor premise).
- **Tier B — Complete Analytic Proofs in Prose (explicitly distinguished in [`paper/main.tex`](paper/main.tex), not in `Audit.lean`):**
  - Exact closed-form $t = 8$ Clifford-PPT witnesses ($d_0(\tau_2) = 64$, $d_0(\tau_4) = 52 + 2\sqrt{574} \approx 99.92 < 128$), the derivation identifying $C_2^{\mathrm{exact}}(4m,2r)$ (for $m \ge 2$, with $2^{4m-3} - \varepsilon 2^{2m-2}$) as the true $d^{-2}$ coefficient, and super-exponential weight decay $p_0 = 2^{-8m^2 + O(m\log m)}$;
  - Explicit real Pauli-SIC witnesses at $m = 1$ ($|H\rangle$) and $m = 4$ (amplitudes $(3, \pm 1, \dots, \pm 1)/\sqrt{24}$, checked by a finite exact integer computation), and the limit deductions drawn from the finite-dimensional Lean inequalities (asymptotic chain of Theorem 3.2, $\frac{17}{8}$ limits of Theorem 5.2);
  - $m = 2$ stabilizer-free support bound ($\ge 8$) and $C = 0$ rigidity;
  - $m = 2k + 1 \ge 5$ stabilizer-free bent $C = 0$ family and rigid phase-lock to Clifford-realness ($\Lambda = 1$);
  - Diagonalized refinement of Theorem 5.8 sharpening the numerator from Lean's matrix-free $4(1-\gamma^2)^3$ to $4(1-\gamma^2)^2$ against $(\beta_m^*)^2$, together with the exact **rank-$2$ arrowhead disproof** (Theorem 5.9) proving $\beta_m^* \ge \sqrt{1 - \frac{D-2}{2(D^2-1)}} \to 1$ and bulk fraction $\le \frac{D-2}{D(D^2-1)} \to 0$ for every $m \ge 1$;
  - Meta-Obstructions #11–#14 (half-MUB 2-copy convex polytope, sliced-$y_H(2D)$ $t \le 8$ symmetric PPT/SoS/$\rho^{\boxtimes 3}$/degree-$\le 8$ minor barrier, depolarizing entropy & Strassen spectrum audit, and rank-$2$ arrowhead same-sign spike cancellation).
- **Tier C — Reproducible Numerical Evidence & Three Surviving Open Conjectures:**
  - All empirical minima tables ($F_n^*$, $\mathcal{J}_m^*$, $\mathcal{J}_{\mathbb{Z}_D}^*$, $SL(2,\mathbb{F}_p)$ Singer torus, $\Lambda$-disjointness, $\beta_m^*$, exact sign-operator spectra), the $t = 12, 16$ Monte Carlo phase-transition scaling ($d_0(4m,2m) = \Theta(2^{4m})$) and heuristic fixed-$t \ge 12$ extension, reproduced verbatim by [`scripts/`](scripts/README.md), together with Conjectures 1–3 in Section 6.3 of [`paper/main.pdf`](paper/main.pdf).

---

## Repository Layout

```text
.
├── AsymptoticMagic/                      # 10 decoupled general-n/m Lean 4 modules (13,405 lines)
│   ├── GaussianInt.lean                  #   36 lines — minimal Z[i] wrapper
│   ├── Basic.lean                        #  368 lines — F_2^n, characters, Walsh–Hadamard inversion
│   ├── PauliGroup.lean                   #  586 lines — matrix-free n-qubit Paulis & pauliMoment4
│   ├── GeneralLowerBound.lean            # 3196 lines — matrix-free Hermitian/trace algebra & Welch
│   ├── ContextualityDefs.lean            #  240 lines — gammaBit, frustPairs, Qminus
│   ├── AsymptoticContextuality.lean      # 2456 lines — 14 audited theorems
│   ├── AsymptoticBarriers.lean           # 1301 lines — 21 audited theorems
│   ├── AsymptoticChar2Theory.lean        # 2206 lines — 26 audited theorems
│   ├── AsymptoticPauliSlicing.lean       # 1715 lines — 16 audited theorems
│   └── AsymptoticSubspaceAndRealSIC.lean # 1301 lines — 14 audited theorems
├── AsymptoticMagic.lean                  #   12 lines — root module export
├── Audit.lean                            #  103 lines — standalone #print axioms audit (91 / 91)
├── Challenge.lean / Solution.lean        # Palomar statement file (40 headline theorems) and proofs
├── comparator.json                       # lake comparator configuration (40 theorems, nanoda enabled)
├── paper/
│   ├── main.tex                          # Complete LaTeX manuscript (native TikZ/pgfplots figures)
│   ├── references.bib                    # Live-verified BibTeX database (Crossref & arXiv checked)
│   └── main.pdf                          # Compiled manuscript (zero Overfull hbox)
├── scripts/                              # 21 deterministic C scripts + 2 Python 3 audit/build tools
│   ├── README.md                         # Exact build/run guide and table-by-table mapping
│   ├── safe_build_ordered.py             # Low-memory sequential Lean builder (8 GB RSS cap)
│   ├── verify_paper_lean_refs.py         # Automated 91/91 theorem & Tier A/B/C cross-check
│   └── *.c                               # 21 self-contained C programs reproducing Tables 2–13
├── ASYMPTOTIC_THEORY_NOTES.md            # Detailed research theory notes
├── PAPER_HANDOFF.md                      # Epistemic tier inventory and handoff specification
└── .github/workflows/lean_ci.yml         # CI pure-kernel hygiene & axiom verification workflow
```

---

## Reproducible Verification

### 1. Low-Memory Lean 4 Build & Pure-Kernel Axiom Audit (Safe on 15 GB RAM / WSL2)

Avoid unbounded parallel `lake build` on memory-constrained machines. Build sequentially under an 8 GB process-group RSS cap and audit all 91 declarations on a single core:

```bash
python3 scripts/safe_build_ordered.py --all
taskset -c 0 lake env lean -M 8192 -j 1 Audit.lean
```

Every one of the 91 audited declarations prints solely `[propext, Classical.choice, Quot.sound]`.

The Palomar comparator check of the 40 headline theorems in `Challenge.lean` against `Solution.lean` is run in CI ([`.github/workflows/lean_ci.yml`](.github/workflows/lean_ci.yml)) as:

```bash
lake build AsymptoticMagic Challenge Solution
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --inadvisably-no-sandbox --config comparator.json
```

### 2. Automated Paper–Lean Cross-Reference & Hygiene Audit

```bash
python3 scripts/verify_paper_lean_refs.py
```

Checks that all 91 declarations in `Audit.lean` exist in source with zero forbidden keywords (`sorry`, `native_decide`, custom `axiom`, `unsafe`, `implemented_by`, `extern`), are 100% cited in `paper/main.tex`, and preserve the Tier A / B / C firewall and Theorem 5.8 dual-exponent precision.

### 3. Reproducing the Manuscript PDF & Numerical Tables

```bash
# Recompile paper/main.pdf (using Tectonic; no external image assets required)
(cd paper && tectonic main.tex)

# Compile and run any companion C script (see scripts/README.md for the full list)
gcc -O3 scripts/slicing_Jm_m1_to_m6.c -lm -o /tmp/slicing_Jm && /tmp/slicing_Jm
gcc -O3 -fopenmp scripts/gnw8_full_ppt_sdp.c -lm -o /tmp/gnw8_sdp && /tmp/gnw8_sdp
```

---

## Authorship & AI Transparency Statement

**Zhaoting Ye** (Independent Researcher, ORCID `0009-0006-8457-0482`) is the sole author of this work and bears full responsibility for all scientific claims. In full transparency, AI reasoning and coding systems (**Gemini 4 Neon** and **Claude Opus 5.5** in **Google Antigravity**) were extensively used under the author's direction for mathematical exploration, Lean 4 formalization, C/Python experimentation, and manuscript drafting. All Tier A claims (91 / 91) are independently guaranteed by Lean 4's pure type-checking kernel, all Tier B claims are proved explicitly in prose in [`paper/main.pdf`](paper/main.pdf), and all Tier C numerical tables are reproduced verbatim by [`scripts/`](scripts/README.md).
