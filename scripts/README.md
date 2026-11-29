# Reproducible Numerical & Verification Scripts

This directory contains all **21 self-contained deterministic C programs** reproducing every numerical table and empirical figure in [`paper/main.tex`](../paper/main.tex), together with two Python 3 standard-library utilities for low-memory Lean 4 verification and automated manuscript auditing.

Every C source file uses fixed deterministic RNG seeds and requires zero external libraries beyond the C math library (`-lm`) and OpenMP (`-fopenmp` where marked).

## Build & Run Commands

```bash
# Single-threaded C scripts:
gcc -O3 scripts/<name>.c -o /tmp/<name> -lm && /tmp/<name>

# OpenMP C scripts (adjust OMP_NUM_THREADS to your machine):
gcc -O3 -fopenmp scripts/<name>.c -o /tmp/<name> -lm && OMP_NUM_THREADS=8 /tmp/<name>
```

## Complete Script Provenance Index

| Script | OpenMP | Paper Section / Table | Reproduces |
|---|---:|---|---|
| `gnw8_full_ppt_sdp.c` | Yes | §4.4, Table 6 | Full $t = 8$ GNW Clifford-PPT SDP ($\mathrm{Sym}^8 + \tau_{1..4}$) lower bounds at $n = 4, 5, 6$ |
| `gnw8_analytic_witnesses.c` | Yes | §4.4, Table 7 | Continuous phase-transition roots $d_0(\tau_3), d_0(\tau_2)=64, d_0(\tau_4)=52+2\sqrt{574}$, $R_8$-ideal supports, and 16-digit $\alpha^{(\tau_4)}$ checks |
| `r4m_check_t8_Mj.c` | No | §4.4 | Exact $\mathrm{Sym}^8$ orbit decomposition of $\tau_k(M_j)$ verifying $Q_{\mathrm{orth}}^{(8,2)}$ and $Q_{\mathrm{orth}}^{(8,4)}$ |
| `r4m_exact_c2_asymptotics.c` | No | §4.4, Table 7 | Exact $d^{-2}$ coefficients $C_2^{\mathrm{exact}}(4m, 2r)$ across $t = 8, 12, 16$ |
| `r4m_t12_t16_transition.c` | Yes | §4.4, Table 7 | Exact $k_{\mathrm{Sym}} \le 2$ plus stratified MC phase transitions for $t = 12$ ($\tau_2, \tau_4, \tau_6$) and $t = 16$ ($\tau_8$) |
| `sign_spectrum_n3_to_n8.c` | Yes | §4.2, Table 3 | Full eigenvalue spectra of $S(\sigma_n^*)$ ($n = 3..8$, bulk `-3 -> -7 -> -15`, $\kappa_{\mathrm{off}}$) and $n = 8$ 9-block Kerdock dissection |
| `gowers_u3_clifford_flow.c` | Yes | §4.3, Table 4 | Gowers-$U^3(\mathbb{F}_2^n)$ surplus split ($E_{\mathrm{amp}}, E_K, E_H$), $S_{\mathrm{indiv,Re}}$, Clifford flow, and $\mathbb{Z}_4, \mathbb{Z}_8$ Zauner SIC contrast |
| `complex_sym_alpha_tilde.c` | Yes | §4.3, Table 5 | Complex-symmetric $\tilde{\alpha}_n^*$ Takagi maximization and Theorem B Parseval verification |
| `max_alpha_cn_n3_to_n8.c` | Yes | §4.3, Table 5 | Direct 3B reverse-boundary maximization of $\alpha_n$ and $c_n$ ($n = 4..9$) |
| `kerdock_n7_n8_n9_check.c` | Yes | §4.3, Table 5 | Analytic CCKS Kerdock refinement at $n = 7, 8, 9$ (peak at $n = 7$, drop at $n = 8, 9$, sparse-spike gap) |
| `phase_states_f2n.c` | Yes | §4.3 & §6.3 | Constant-amplitude $\mathbb{F}_2^n$ phase-state minima ($n = 2..7$) and $H(a,u)^2$ participation ratios |
| `slicing_Jm_m1_to_m6.c` | No | §5.5, Table 8 | Exact Pauli-slicing identity verification, $\mathcal{J}_m^*$ and $\mathcal{J}_m^{\mathrm{wt}*}$ ($m = 1..6$), and $F_6^* = 2.601601$ |
| `slicing_Jm_m7_anatomy.c` | Yes | §5.5, Table 8 | $m = 7$ bounce test ($\mathcal{J}_7^* = 2.815825$) and adversarial coherent MUB-half superpositions ($m = 3..7$) |
| `slicing_C0_classification.c` | Yes | §5.5, Table 9 | Exact $C = 0$ support-disjoint minimizers ($m = 2..5$) and 9-block Kerdock $m = 7$ slice |
| `slicing_ZD_and_C0.c` | No | §6.1, Table 12 | Cross-group $\mathcal{J}_{\mathbb{Z}_D}^*$ and `170/170` cyclic-group $C = 0$ stabilizer-collapse checks ($D = 2..32$) |
| `slicing_primes_and_real.c` | No | §3.3 & §6.1, Tables 2 & 12 | High-precision $\mathcal{J}_{\mathbb{Z}_D}^*$ ($D = 5..32$), hard-cap $C_{\min}(\tau)$, and real-state minima ($m = 2..6$) |
| `bent_C0_and_Lambda_m2_to_m5.c` | No | §5.3 & §5.5, Table 10 | Machine-precision verification of the $m = 5, 7$ stabilizer-free bent $C = 0$ family and $\Lambda \le \tau$ ratio table ($m = 2..5$) |
| `Zp_anatomy_and_Lambda_m6.c` | No | §5.5 & §6.1, Table 10 | Prime $\mathbb{Z}_5, \mathbb{Z}_7, \mathbb{Z}_{11}$ minimizer anatomy and $m = 6$ $\Lambda \le \tau$ stress test |
| `singer_torus_Zp.c` | No | §6.1, Table 13 | Exact $SL(2, \mathbb{F}_p)$ Weil-representation Singer-torus eigenstates ($p = 5..97$, $\mathcal{J} \to 3.0$, $p = 7$ global optimum) |
| `verify_real_sic_and_subspace.c` | No | §3.3 & §5.2, Table 2 | $m = 4$ 135-point Real Pauli-SIC ($F_4 = 8/3$), real-state minima ($m = 5, 6$), and Theorem 17.5 subspace/coset identity checks |
| `indefinite_spread_and_entropy_audit.c` | No | §5.4–5.5 & §6.2, Table 11 | Exact rank-$2$ arrowhead $\tau^{\mathrm{arrow}}$ ($\beta_m^* \to 1$), diffuse-basin local search, tensor-seeded $\alpha_m^*$ ($\mathbb{F}_2^m$ and $\mathbb{Z}_p$), and Shannon entropy deficit / depolarizing-flow audit |

## Python Utilities

- `safe_build_ordered.py`: Single-module topological Lean 4 builder with 2-core affinity (`taskset -c 0,1`) and an 8,000 MB process-group RSS cap for memory-constrained environments (such as 15 GB WSL2).
- `verify_paper_lean_refs.py`: Zero-dependency Python 3 audit verifying that all 91 declarations in [`Audit.lean`](../Audit.lean) exist in `AsymptoticMagic/*.lean` with zero forbidden keywords, are 100% cited in `paper/main.tex`, and respect the Tier A/B/C firewall (including the dual-exponent statement of Theorem 18.1).
