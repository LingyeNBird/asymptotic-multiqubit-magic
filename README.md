# Asymptotic Multi-Qubit Magic, Pauli-Slicing Renormalization, and Structural Barriers to Welch-Bound Saturation

Pure-kernel **Lean 4** (`v4.36.0` + Mathlib4) formalization (**91 / 91** general-$n$ / general-$m$ theorems in [`Audit.lean`](Audit.lean), zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) — cleanly decoupled from finite-dimensional 4-qubit search certificates (10 lean modules, ~13.4k lines total).

## Headline Machine-Verified Results

1. **Exact Asymptotic Pauli Contextuality Scaling (`AsymptoticContextuality.lean`)**:
   - $\frac{1}{7} 2^{-n/2} \le 1 - 2\rho_n^* < \frac{2\sqrt{2^n+1}}{2^n+2}$ on $W(2n-1,2)$ and $\mathcal{Q}^-(2n-1,2)$, plus exact all-$n$ `spike` suboptimality ($\Theta(2^{-n})$).
2. **Twin-Star Complex & Real Pauli-SIC Classifications & LP Barriers (`AsymptoticBarriers.lean`, `AsymptoticSubspaceAndRealSIC.lean`)**:
   - 3-line cubic-trace classification of Complex Pauli-SICs ($n \in \{1, 3\}$) and Real Pauli-SICs ($m \in \{1, 4\}$) from the same Diophantine equation $2^k + 1 = s^2$;
   - Quantitative double equivalence $\liminf F_n^* = 2 \Rightarrow \limsup \alpha_n^* = 1 \Leftrightarrow \limsup c_n^* = 2$;
   - Pure-$c_p^2$ / Bell-sampling Delsarte LP barrier (`qSIC_*`).
3. **Characteristic-2 Gowers-$U^3$ Structure & General-$t = 4m$ Clifford-PPT Obstructions (`AsymptoticChar2Theory.lean`)**:
   - $E_{\mathrm{amp}} + E_K + E_H$ box decomposition, single-coset Welch floor $\frac{2d(d-17)}{(d+1)^2} \to 2$, complex-symmetric symplectic WHT duality, quartic trace sandwich, $q=2$ Chu–Vandermonde telescoping, $O^\varepsilon(2s,2)$ bidiagonal recurrence, universal stabilizer ratio, and permanent $C_2 > 0$ sign flip for $t \ge 16$.
4. **Pauli-Slicing Renormalization & Unconditional Constant-Gap Theorems (`AsymptoticPauliSlicing.lean`, `AsymptoticSubspaceAndRealSIC.lean`)**:
   - Exact $k = 1$ slicing identity, explicit elementary Clifford conjugation to $Z_0$, universal reduction $(1 - (2^{m+1}+1)^{-1/2})^4 \mathcal{J}_m \le F_{m+1}$, complex-symmetric self-duality;
   - Hyperplane, quadric, and all-$k$ additive-subgroup mass concentration yielding **unconditional $\frac{17}{8} = 2.125 > 2$ constant gaps** for real-sliced and stabilizer-sliced pairs;
   - Self-dual twisted autocorrelation Identities I & II and unconditional indefinite $(1,1)$-spread $\beta_m^*$ reduction.

## Safe Low-Memory Verification (15 GB RAM / WSL2)

```bash
python3 idea/safe_build_ordered.py AsymptoticMagic.Basic AsymptoticMagic.GaussianInt ...
lake env lean -M 8192 -j 1 Audit.lean
```

See [`PAPER_HANDOFF.md`](PAPER_HANDOFF.md) and [`ASYMPTOTIC_THEORY_NOTES.md`](ASYMPTOTIC_THEORY_NOTES.md) for the complete Tier A / B / C claim firewall and manuscript plan.
