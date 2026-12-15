module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Challenge: Asymptotic Multi-Qubit Magic, Structural Barriers to Welch-Bound Saturation, and Pauli-Slicing Renormalization

This trusted statement file defines all mathematical objects for general `n`-qubit / `m`-qubit
pure states `|ψ⟩ ∈ (ℂ²)^⊗n` using Mathlib alone and states the **40 headline Tier A theorems**
spanning all four pillars of the manuscript (paired with all 91 / 91 declarations audited in
`Audit.lean`):

1. **Pillar 1 — Asymptotic Pauli Contextuality Scaling on `W(2n-1, 2)` and Elliptic Quadric
   Spectral Upper Bound (Theorem 3.1, 6 theorems)**:
   - `frustPairs_ge_spectral`, `elliptic_frustPairs_ge_spectral`: universal spectral upper bounds
     `1 - 2 ρₙ ≤ 2 √(2ⁿ + 1) / (2ⁿ + 2)` on `W(2n-1, 2)` (`n ≥ 2`) and on every elliptic quadric
     `Q⁻(2n-1, 2)` (`n ≥ 3`).
   - `avg_pauliExpect_z4Phase_eq_centralBinom`, `exists_signAssign_omega_inv_sqrt`: exact finite
     `ℤ₄`-phase central-binomial averaging identity and matching lower bound
     `1 - 2 ρₙ(s) ≥ (1 / 7) 2⁻ⁿ/²` on `W(2n-1, 2)` (`n ≥ 4`), establishing two-sided scaling
     `1 - 2 ρₙ* = Θ(2⁻ⁿ/²)` on `W(2n-1, 2)`.
   - `spikeSign_frust_gap_eq`, `spikeSign_strictly_suboptimal_asymptotic`: exact all-`n` spike
     frustration gap `9 (d - 2) / ((d + 1)(d + 2)) = Θ(2⁻ⁿ)` on `W(2n-1, 2)` (under Lean's `mod 2`
     Pauli phase convention `pauliPh (a, b) = i^{(a·b) mod 2}`, giving `18/90` frustrated ordered
     pairs at `n = 2`) and strict suboptimality for `n ≥ 12`.
2. **Pillar 2 — Quantitative Asymptotic-Chain Ingredients, Twin-Star Pauli-SIC Exclusion, and LP /
   Arithmetic Barriers (Theorems 3.2–3.3, Propositions 4.1–4.2, 11 theorems)**:
   - `pauliMoment4_ge_of_contextuality_const`, `pauliAlpha_ge_of_pauliMoment4`,
     `exists_unit_state_pauliAlpha_ge_of_frustPairs`: three quantitative ingredients of the
     asymptotic chain `liminf Fₙ* = 2 ⇒ limsup αₙ* = 1 ⇔ limsup cₙ* = 2` (bounding `Fₙ` from a
     contextuality cap `c < 2`, bounding `αₙ` from `Fₙ`, and extracting a unit state satisfying
     `√((d - 1) / d) · (d + 2) / (2 √(d (d + 1))) · cₙ(s) ≤ αₙ(ψ)` where `cₙ(s) = √d (1 - 2 ρₙ(s))`
     and the prefactor tends to `1 / 2`; the direct forward Rayleigh cubic step `αₙ* → 1 ⇒ cₙ* → 2`
     uses `matTr_cube_ge_of_rayleigh` and `signCubeSum_ge_of_L1`, audited in `Audit.lean` and proved
     in Theorem 3.2(i) of the manuscript).
   - `no_pauli_sic_via_cubic_trace`, `pauliMoment4_real_state_ge`, `no_real_pauli_sic_all`:
     elementary three-line cubic-trace proof independently establishing Godsil–Roy's (2009) complex
     Pauli-SIC non-existence (`n ≥ 2, n ≠ 3`), alongside the universal real-state lower bound
     `3D/(D+2)` and the real Pauli-SIC exclusion theorem (`m ≥ 2, m ≠ 4`, which strictly separates
     every real unit state from `3D/(D+2)` in those dimensions; attainability at `m ∈ {1, 4}` is
     outside `Challenge.lean`).
   - `sympWHT_qSIC_eq`, `sympWHT_qSIC_pow_nonneg`, `qSIC_moment4_eq_welch`: sign-blind LP barrier
     over the normalized squared Pauli expectation distribution `p(r) = c_r(ψ)² / d` showing `qSIC`
     attains the Welch objective `2d/(d+1)` while satisfying nonnegativity, normalization,
     `q(0) = 1/d`, symplectic WHT self-duality, and `sympWHT (qSIC^k) ≥ 0` (`∀ k`).
   - `signMat_add_id_half_gaussInt`, `compBasisIPR_sub_welch_sq_le`: Gaussian-integer congruence
     `(S(σ) + I) / 2 ∈ M_d(ℤ[i])` and the finite-dimensional IPR bound
     `(I₂(ψ) - 2d/(d+1))² ≤ (d - 1)(Fₙ(ψ) - 2d/(d+1))` (implying `I₂(ψ) → 2` for Welch surplus `o(1/d)`).
3. **Pillar 3 — Characteristic-2 Gowers-`U³` Anatomy, Complex-Symmetric Duality, 3B Quartic
   Sandwich, Fermat Rigidity, and `R_{4m}`-PPT Algebraic Core (Theorems 4.3 & 4.5, 9 theorems)**:
   - `pauliMoment4_sub_welch_eq_gowers`: exact positive-definite Welch-surplus decomposition
     `Fₙ - 2d/(d+1) = E_amp + E_K + E_H`.
   - `indivCosetReEnergy_ge_welch_floor`: single-coset Welch lower bound
     `2 d (d - 17) / (d + 1)² ≤ indivCosetReEnergy ψ` for any unit state with zero-shift probability
     autocorrelation `r₀ = probAutocorr ψ 0 = 2 / (d + 1)` (lower bound tending to `2` as `n → ∞`).
   - `sum_symPauliNormSq_sub_ideal_sq`, `pauliMoment4_sub_welch_ge_symPauliAlpha`: exact
     complex-symmetric `Σ = |ψ⟩⟨ψ*|` Parseval flatness and Takagi lower bound.
   - `pauliAlpha_pow_four_le_signMat_fourth`, `signMat_fourth_le_sq_of_alpha_bound`: exact
     quartic trace sandwich `(αₙ*)⁴ ≤ max_σ Tr(S(σ)⁴) / T₂² ≤ (αₙ*)²`.
   - `int_sq_add_sq_eq_pow_four`: elementary Fermat two-squares `ℤ₄`-rigidity core (`R² + I² = 4ᵐ`).
   - `orthProjCoeff_sum_eq_stabilizer_ratio`, `c2_cancellation_pos_ge_16`: universal `O^ε(2s, 2)`
     stabilizer ratio and permanent `t = 4m ≥ 16` sign flip for the exact `d⁻²` coefficient
     `C₂^exact(4m, 2r) > 0` (exact Arf term `2^{4m-3} - ε 2^{2m-2}` for both `ε = (-1)^{m+r} = ±1`).
4. **Pillar 4 — Pauli-Slicing Renormalization, Finite-Dimensional Lower Bounds Converging to
   `17 / 8 > 2` for Structured Slices, Twisted Autocorrelation Identities, and Indefinite
   `(1, 1)`-Spread Reduction (Theorems 5.1, 5.2, 5.4, 5.8, 14 theorems)**:
   - `twoStateJ_ge_two_sub_inv_add_overlap`, `twoStateJ_eq_dual_symPauli`,
     `pauliMoment4_slicing_identity`, `pauliMoment4_ge_twoStateJ_universal`: exact `k = 1`
     positive-definite `Z₀`-slicing identity, complex-symmetric self-duality of `𝒥ₘ`, and the
     existential lower-bound reduction `∀ ψ, ∃ unit φ₀ φ₁, (1 - (2^{m+1} + 1)^{-1/2})⁴ 𝒥ₘ(φ₀, φ₁) ≤ F_{m+1}(ψ)`
     (constructed in the proof via Clifford conjugation to `Z₀` and slicing).
   - `twoStateJ_ge_seventeen_eighths_of_real`, `twoStateJ_gt_two_of_real`,
     `twoStateJ_ge_seventeen_eighths_of_stabilizer`, `twoStateJ_gt_two_of_stabilizer`,
     `twoStateJ_ge_two_add_subspace_gap`, `twoStateJ_ge_of_k_stabilizers`: explicit
     finite-dimensional lower bounds on `𝒥ₘ(φ₁, φ₂)` converging to `17 / 8 = 2.125` as `m → ∞`
     (and strictly `> 2` for all `m ≥ 4`) whenever at least one unit slice has unit
     complex-symmetric Pauli weight (`∃ p, symPauliNormSq φ p = 1`) or a non-identity Pauli
     stabilizer (`∃ q ≠ 0, c_q(φ)² = 1`), together with all-`k` arbitrary additive-subgroup bounds.
   - `crossPauli_selfDual_deriv`, `crossPauli_autocorr_outer`: exact self-dual twisted
     autocorrelation Identities I & II.
   - `twoState_indefiniteSpread_ge`, `twoState_indefiniteSpread_le_of_bulkFloor`: matrix-free
     indefinite `(1, 1)`-spread reduction (exact Lean numerator `4 (1 - γ²)³`) and the bulk-eigenvalue
     floor implication (assuming the floor after removing every distinct index pair `i_max ≠ i_min`).
-/

@[expose] public section

namespace AsymptoticMagic.Challenge

open scoped Classical

/-! ### Section 1: Binary Vector Space `𝔽₂ⁿ`, `n`-Qubit Pauli Group, and Quadratic Forms -/

/-- Binary vector space `𝔽₂ⁿ = Fin n → ZMod 2`. -/
abbrev F2 (n : ℕ) := Fin n → ZMod 2

/-- Standard bilinear dot product on `𝔽₂ⁿ`. -/
def dot {n : ℕ} (x y : F2 n) : ZMod 2 := ∑ i : Fin n, x i * y i

/-- Integer sign character `(-1)^(x · y) ∈ {-1, 1}`. -/
def chi {n : ℕ} (x y : F2 n) : ℤ := if dot x y = 0 then 1 else -1

/-- `n`-qubit pure state vector `|ψ⟩ ∈ (ℂ²)^⊗n`, represented as `F2 n → ℂ`. -/
abbrev QState (n : ℕ) := F2 n → ℂ

/-- Hermitian inner product `⟨ψ | φ⟩ = ∑_x conj(ψ x) * φ x`. -/
def innerProd {n : ℕ} (ψ φ : QState n) : ℂ :=
  ∑ x : F2 n, star (ψ x) * φ x

/-- Unit-norm state condition `⟨ψ | ψ⟩ = 1`. -/
def IsUnitState {n : ℕ} (ψ : QState n) : Prop :=
  innerProd ψ ψ = 1

/-- Phase-space index `(a, b) ∈ 𝔽₂ⁿ × 𝔽₂ⁿ` labeling the Hermitian Pauli `P_{(a,b)} = i^(a·b) Z^b X^a`. -/
abbrev PauliIdx (n : ℕ) := F2 n × F2 n

/-- Symplectic inner product `ω((a, b), (a', b')) = a · b' + b · a' ∈ 𝔽₂`. -/
def symp {n : ℕ} (p q : PauliIdx n) : ZMod 2 :=
  dot p.1 q.2 + dot p.2 q.1

/-- Integer symplectic sign `(-1)^{ω(p, q)} ∈ {-1, 1}`. -/
def sympSign {n : ℕ} (p q : PauliIdx n) : ℤ :=
  if symp p q = 0 then 1 else -1

/-- Phase factor `i^{(a·b) mod 2}` ensuring `P_{(a,b)} = i^{(a·b) mod 2} Z^b X^a` is Hermitian and
    involutive (differs from the tensor-product `mod 4` convention by the diagonal sign gauge
    `η(a, b) = (-1)^{⌊|a ∧ b|/2⌋}`). -/
def pauliPh {n : ℕ} (p : PauliIdx n) : ℂ :=
  if dot p.1 p.2 = 0 then 1 else Complex.I

/-- Action of the Hermitian involutive Pauli operator `P_{(a,b)}` on `ψ : QState n`. -/
def pauliApply {n : ℕ} (p : PauliIdx n) (ψ : QState n) : QState n :=
  fun x => pauliPh p * (chi p.2 x : ℂ) * ψ (x + p.1)

/-- Pauli composition phase `γ(p, q) ∈ {±1, ±i}` satisfying `P_p P_q = γ(p, q) P_{p+q}`. -/
def pauliPhase {n : ℕ} (p q : PauliIdx n) : ℂ :=
  pauliPh p * pauliPh q * (chi q.2 p.1 : ℂ) * star (pauliPh (p + q))

/-- Pauli 4th moment `F_n(ψ) = ∑_{p ∈ 𝔽₂²ⁿ} |⟨ψ | P_p | ψ⟩|⁴` of an `n`-qubit state `ψ`. -/
noncomputable def pauliMoment4 (n : ℕ) (ψ : QState n) : ℝ :=
  ∑ p : PauliIdx n, (Complex.normSq (innerProd ψ (pauliApply p ψ))) ^ 2

/-- Canonical quadratic form `Q₀(a, b) = a · b` (`0` on real-symmetric Paulis, `1` on antisymmetric). -/
def quadForm0 {n : ℕ} (p : PauliIdx n) : ZMod 2 := dot p.1 p.2

/-- Shifted quadratic form `Q_c(p) = Q₀(p) + ω(c, p)`. -/
def quadForm {n : ℕ} (c p : PauliIdx n) : ZMod 2 := quadForm0 p + symp c p

/-- Non-identity Pauli indices `𝔽₂²ⁿ \ {0}`. -/
def nzPts (n : ℕ) : Finset (PauliIdx n) :=
  Finset.univ.erase 0

/-- Symmetric Pauli indices `{p ∈ 𝔽₂²ⁿ : Q₀(p) = 0}`. -/
def symPts (n : ℕ) : Finset (PauliIdx n) :=
  Finset.univ.filter fun p : PauliIdx n => quadForm0 p = 0

/-! ### Section 2: Symplectic Contextuality, `ℤ₄`-Phase States, and Pauli Sign Operators -/

/-- Commuting Pauli product sign exponent `Q₀(p) Q₀(q) + p.1 · q.2 ∈ 𝔽₂`. -/
def gammaBit {n : ℕ} (p q : PauliIdx n) : ZMod 2 :=
  quadForm0 p * quadForm0 q + dot p.1 q.2

/-- Commuting Pauli product sign `(-1)^{γ(p, q)} ∈ {-1, 1}`. -/
def gammaSgn {n : ℕ} (p q : PauliIdx n) : ℤ :=
  if gammaBit p q = 0 then 1 else -1

/-- Valid `±1` sign assignment on `𝔽₂²ⁿ \ {0}` (with `s 0 = 0`). -/
def IsSignAssign {n : ℕ} (s : PauliIdx n → ℤ) : Prop :=
  s 0 = 0 ∧ ∀ p : PauliIdx n, p ≠ 0 → s p = 1 ∨ s p = -1

/-- Number of ordered commuting distinct pairs `(p, q)` in `S` frustrated by `s`. -/
def frustPairs {n : ℕ} (S : Finset (PauliIdx n)) (s : PauliIdx n → ℤ) : ℕ :=
  ((S ×ˢ S).filter fun pq =>
    pq.1 ≠ pq.2 ∧ symp pq.1 pq.2 = 0 ∧
    gammaSgn pq.1 pq.2 * s pq.1 * s pq.2 * s (pq.1 + pq.2) = -1).card

/-- Nonzero points of the quadric `Q_c = 0` (elliptic quadric `Q⁻(2n-1, 2)` when `Q₀(c) = 1`). -/
def Qminus {n : ℕ} (c : PauliIdx n) : Finset (PauliIdx n) :=
  (nzPts n).filter fun p => quadForm c p = 0

/-- Fourth root of unity `i^z` for `z : ZMod 4`. -/
def z4Pow (z : ZMod 4) : ℂ :=
  match z.val with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

/-- Quaternary phase state `|ψ_f⟩ = 2^{-n/2} ∑_x i^{f(x)} |x⟩` for `f : F2 n → ZMod 4`. -/
noncomputable def z4PhaseState {n : ℕ} (f : F2 n → ZMod 4) : QState n :=
  fun x => (((1 / Real.sqrt ((2 : ℝ) ^ n)) : ℝ) : ℂ) * z4Pow (f x)

/-- `GL(n, 𝔽₂)`-invariant spike sign assignment (`+1` on `{X^a}` and `{Z^b}`, `-1` elsewhere). -/
def spikeSign (n : ℕ) (p : PauliIdx n) : ℤ :=
  if p = 0 then 0 else if p.1 = 0 ∨ p.2 = 0 then 1 else -1

/-- Matrix operator on `(ℂ²)^⊗n`, represented as `F2 n → F2 n → ℂ`. -/
abbrev QMat (n : ℕ) := F2 n → F2 n → ℂ

/-- Matrix multiplication `(A B)_{x, y} = ∑_z A_{x, z} B_{z, y}`. -/
def matMul {n : ℕ} (A B : QMat n) : QMat n :=
  fun x y => ∑ z : F2 n, A x z * B z y

/-- Identity matrix `I_{x, y} = δ_{x, y}`. -/
def matId (n : ℕ) : QMat n :=
  fun x y => if x = y then 1 else 0

/-- Matrix trace `Tr(A) = ∑_x A_{x, x}`. -/
def matTr {n : ℕ} (A : QMat n) : ℂ :=
  ∑ x : F2 n, A x x

/-- Matrix-vector application `(A ψ)_x = ∑_y A_{x, y} ψ_y`. -/
def matApply {n : ℕ} (A : QMat n) (ψ : QState n) : QState n :=
  fun x => ∑ y : F2 n, A x y * ψ y

/-- Matrix representation of the Hermitian Pauli operator `P_p`. -/
def pauliMat {n : ℕ} (p : PauliIdx n) : QMat n :=
  fun x y => if y = x + p.1 then pauliPh p * (chi p.2 x : ℂ) else 0

/-- Real Pauli expansion `S(a) = ∑_p a_p P_p`. -/
def pauliExpand {n : ℕ} (a : PauliIdx n → ℝ) : QMat n :=
  fun x y => ∑ p : PauliIdx n, (a p : ℂ) * pauliMat p x y

/-! ### Section 3: Barriers, Gowers-`U³`, Complex-Symmetric Weights, `R_{4m}`-PPT, and Pauli Slicing -/

/-- Non-identity Pauli `L₁` norm `L₁(ψ) = ∑_{p ≠ 0} |⟨ψ | P_p | ψ⟩|`. -/
noncomputable def pauliL1 {n : ℕ} (ψ : QState n) : ℝ :=
  ∑ p ∈ nzPts n, |(innerProd ψ (pauliApply p ψ)).re|

/-- Normalized Pauli `L₁` ratio `αₙ(ψ) = L₁(ψ) / √(d (d² - 1)) ∈ [0, 1]`. -/
noncomputable def pauliAlpha {n : ℕ} (ψ : QState n) : ℝ :=
  pauliL1 ψ / Real.sqrt ((2 : ℝ) ^ n * (((2 : ℝ) ^ n) ^ 2 - 1))

/-- Flat pseudo-SIC probability distribution on `𝔽₂²ⁿ`: `q(0) = 1/d`, `q(p ≠ 0) = 1/(d(d+1))`. -/
noncomputable def qSIC (n : ℕ) (p : PauliIdx n) : ℝ :=
  if p = 0 then 1 / (2 : ℝ) ^ n else 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))

/-- Symplectic Walsh–Hadamard transform `f̂(r) = ∑_p (-1)^{ω(r, p)} f(p)`. -/
noncomputable def sympWHT {n : ℕ} (f : PauliIdx n → ℝ) (r : PauliIdx n) : ℝ :=
  ∑ p : PauliIdx n, (sympSign r p : ℝ) * f p

/-- Computational-basis inverse participation ratio `I₂(ψ) = 2ⁿ ∑_x |ψ_x|⁴`. -/
noncomputable def compBasisIPR {n : ℕ} (ψ : QState n) : ℝ :=
  (2 : ℝ) ^ n * ∑ x : F2 n, (Complex.normSq (ψ x)) ^ 2

/-- Computational-basis Born probability `p_x = |ψ_x|²`. -/
noncomputable def probDist {n : ℕ} (ψ : QState n) (x : F2 n) : ℝ :=
  Complex.normSq (ψ x)

/-- Computational-basis probability autocorrelation `r_a = ∑_x p_x p_{x+a}`. -/
noncomputable def probAutocorr {n : ℕ} (ψ : QState n) (a : F2 n) : ℝ :=
  ∑ x : F2 n, probDist ψ x * probDist ψ (x + a)

/-- Complex characteristic-2 Gowers-`U³` box sum `H_C(a, u)`. -/
def gowersBoxC {n : ℕ} (ψ : QState n) (a u : F2 n) : ℂ :=
  ∑ x : F2 n, ψ x * star (ψ (x + a)) * star (ψ (x + u)) * ψ (x + a + u)

/-- Real part of the characteristic-2 Gowers-`U³` box sum `H(a, u)`. -/
def gowersBox {n : ℕ} (ψ : QState n) (a u : F2 n) : ℝ :=
  (gowersBoxC ψ a u).re

/-- Diagonal squared-amplitude overlap `K(a) = H(a, a)`. -/
def sqOverlap {n : ℕ} (ψ : QState n) (a : F2 n) : ℝ :=
  gowersBox ψ a a

/-- Per-coset real-part energy `S_{indiv,Re}(ψ)`. -/
noncomputable def indivCosetReEnergy {n : ℕ} (ψ : QState n) : ℝ :=
  let S : Finset (F2 n) := Finset.univ.erase 0
  4 * (2 : ℝ) ^ n * ∑ a ∈ S, ∑ u ∈ S.erase a,
    ∑ x : F2 n, ((ψ x * star (ψ (x + a)) * star (ψ (x + u)) * ψ (x + a + u)).re) ^ 2

/-- Complex-symmetric Pauli expectation `c̃_p(ψ) = ⟨ψ* | P_p | ψ⟩`. -/
def symPauliExpect {n : ℕ} (ψ : QState n) (p : PauliIdx n) : ℂ :=
  innerProd (fun x => star (ψ x)) (pauliApply p ψ)

/-- Complex-symmetric Pauli weight `w_p(ψ) = |⟨ψ* | P_p | ψ⟩|²`. -/
noncomputable def symPauliNormSq {n : ℕ} (ψ : QState n) (p : PauliIdx n) : ℝ :=
  Complex.normSq (symPauliExpect ψ p)

/-- Complex-symmetric `L₁` norm `∑_{Q₀(p)=0} |⟨ψ* | P_p | ψ⟩|`. -/
noncomputable def symPauliL1 {n : ℕ} (ψ : QState n) : ℝ :=
  ∑ p ∈ symPts n, ‖symPauliExpect ψ p‖

/-- Normalized complex-symmetric ratio `α̃ₙ(ψ) = symPauliL1 ψ / (d √((d + 1) / 2))`. -/
noncomputable def symPauliAlpha {n : ℕ} (ψ : QState n) : ℝ :=
  symPauliL1 ψ / ((2 : ℝ) ^ n * Real.sqrt (((2 : ℝ) ^ n + 1) / 2))

/-- Witt index `ν` of `O^ε(2s, 2)` (`s` if `ε = 1`, else `s - 1`). -/
def wittIdx (s : ℕ) (ε : ℤ) : ℕ :=
  if ε = 1 then s else s - 1

/-- Number `N_j(s, ε)` of `j`-dimensional totally singular subspaces in `O^ε(2s, 2)`. -/
noncomputable def orthSubspaceCount (s : ℕ) (ε : ℤ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j,
    (((2 : ℝ) ^ (s - i) - (ε : ℝ)) * ((2 : ℝ) ^ (s - 1 - i) + (ε : ℝ))) /
      ((2 : ℝ) ^ (i + 1) - 1)

/-- Orthogonal projector expansion coefficient `c_j(s, ε; d)` of `Q_orth^{(4m, 2r)}(d)`. -/
noncomputable def orthProjCoeff (s : ℕ) (ε : ℤ) (d : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (2 : ℝ) ^ (j * (j - 1) / 2) * orthSubspaceCount s ε j /
    ∏ i ∈ Finset.range j, (d + (2 : ℝ) ^ (2 * s - 2 - i))

/-- Exact universal `d⁻²` asymptotic coefficient `C₂^exact(4m, 2r)` of `E_orth(4m, 2r; d) / p₀`
    (with exact non-singular vector count `2^{4m-3} - ε 2^{2m-2}`, where `ε = (-1)^{m+r}`). -/
noncomputable def c2Coeff (m r : ℕ) : ℝ :=
  let t : ℝ := 4 * (m : ℝ)
  let k : ℝ := 2 * (r : ℝ)
  let a : ℝ := t - k
  let ε : ℝ := (-1 : ℝ) ^ (m + r)
  ((2 : ℝ) ^ (4 * m - 3) - ε * (2 : ℝ) ^ (2 * m - 2)) -
    a * (a - 1) / 2 - k * (k - 1) / 2 -
    (a * (a - 1) * (a - 2) * k + a * k * (k - 1) * (k - 2)) / 12 -
    a * k * (1 + (t - 2) * (t - 3) / 4)

/-- Two-state Pauli-squared overlap `Gₘ(φ₁, φ₂) = ∑_r c_r(φ₁)² c_r(φ₂)²`. -/
noncomputable def pauliOverlap4 {m : ℕ} (φ₁ φ₂ : QState m) : ℝ :=
  ∑ r : PauliIdx m,
    (innerProd φ₁ (pauliApply r φ₁)).re ^ 2 * (innerProd φ₂ (pauliApply r φ₂)).re ^ 2

/-- Two-state cross-Pauli relative-phase term `Q_phase(φ₁, φ₂)`. -/
noncomputable def pauliCrossPhaseTerm {m : ℕ} (φ₁ φ₂ : QState m) : ℝ :=
  ∑ r : PauliIdx m,
    ((innerProd φ₁ (pauliApply r φ₂)).re ^ 2 - (innerProd φ₁ (pauliApply r φ₂)).im ^ 2) ^ 2

/-- Non-identity Pauli support overlap `C(φ₁, φ₂) = ∑_{r ≠ 0} c_r(φ₁)² c_r(φ₂)²`. -/
noncomputable def pauliSupportOverlap {m : ℕ} (φ₁ φ₂ : QState m) : ℝ :=
  ∑ r ∈ nzPts m,
    (innerProd φ₁ (pauliApply r φ₁)).re ^ 2 * (innerProd φ₂ (pauliApply r φ₂)).re ^ 2

/-- Two-state Pauli support-disjointness functional
    `𝒥ₘ(φ₁, φ₂) = (Fₘ(φ₁) + Fₘ(φ₂)) / 8 + (5 / 4) Gₘ(φ₁, φ₂)`. -/
noncomputable def twoStateJ {m : ℕ} (φ₁ φ₂ : QState m) : ℝ :=
  (pauliMoment4 m φ₁ + pauliMoment4 m φ₂) / 8 + (5 / 4 : ℝ) * pauliOverlap4 φ₁ φ₂

/-- Qubit-`0` `|0⟩`-slice of an `(m + 1)`-qubit state `ψ`. -/
def slice0 {m : ℕ} (ψ : QState (m + 1)) : QState m := fun x => ψ (Fin.cons 0 x)

/-- Qubit-`0` `|1⟩`-slice of an `(m + 1)`-qubit state `ψ`. -/
def slice1 {m : ℕ} (ψ : QState (m + 1)) : QState m := fun x => ψ (Fin.cons 1 x)

/-! ============================================================================
### Pillar 1: Exact Asymptotic Pauli Contextuality Scaling (Theorem 3.1, 6 theorems)
============================================================================ -/

/-- [1] Universal spectral contextuality density bound on `W(2n-1, 2)` for all `n ≥ 2`. -/
theorem frustPairs_ge_spectral {n : ℕ} (hn : 2 ≤ n) {s : PauliIdx n → ℤ} (hs : IsSignAssign s) :
    1 - 2 * (frustPairs (nzPts n) s : ℝ) /
        (((2 ^ (2 * n) - 1) * (2 ^ (2 * n - 1) - 2) : ℕ) : ℝ) ≤
      2 * Real.sqrt ((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n + 2) := by
  sorry

/-- [2] Universal Kramers spectral frustration-density bound on every elliptic quadric
    `Q⁻(2n-1, 2)` for all `n ≥ 3`. -/
theorem elliptic_frustPairs_ge_spectral {n : ℕ} (hn : 3 ≤ n)
    {c0 : PauliIdx n} (hc0 : quadForm0 c0 = 1)
    {s : PauliIdx n → ℤ} (hs : IsSignAssign s) :
    let Lq : ℝ := (((2 ^ (n - 1) - 1) * (2 ^ n + 1) * (2 * ((2 ^ (n - 2) - 1) * (2 ^ (n - 1) + 1))) : ℕ) : ℝ)
    1 - 2 * (frustPairs (Qminus c0) s : ℝ) / Lq ≤
      2 * Real.sqrt ((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n + 2) := by
  sorry

/-- [3] Exact finite `ℤ₄`-phase averaging identity via central binomials (`n ≥ 1, a ≠ 0`). -/
theorem avg_pauliExpect_z4Phase_eq_centralBinom {n : ℕ} (hn : 1 ≤ n)
    {a : F2 n} (ha : a ≠ 0) (b : F2 n) :
    ∑ f : F2 n → ZMod 4, |(innerProd (z4PhaseState f) (pauliApply (a, b) (z4PhaseState f))).re| =
      (4 : ℝ) ^ (2 ^ n) * ((Nat.choose (2 ^ n) (2 ^ (n - 1)) : ℝ) / (2 : ℝ) ^ (2 ^ n)) := by
  sorry

/-- [4] Exact asymptotic lower bound `1 - 2 ρₙ(s) ≥ (1 / 7) / √(2ⁿ)` for all `n ≥ 4`. -/
theorem exists_signAssign_omega_inv_sqrt {n : ℕ} (hn : 4 ≤ n) :
    ∃ s : PauliIdx n → ℤ, IsSignAssign s ∧
      (1 / 7 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) ≤
        1 - 2 * (frustPairs (nzPts n) s : ℝ) /
          (((2 ^ (2 * n) - 1) * (2 ^ (2 * n - 1) - 2) : ℕ) : ℝ) := by
  sorry

/-- [5] Exact all-`n` frustration gap of `spikeSign n`: `9 (2ⁿ - 2) / ((2ⁿ + 1)(2ⁿ + 2))` (`n ≥ 2`),
    evaluated under Lean's `mod 2` Pauli phase convention (`18/90` frustrated ordered pairs at `n = 2`;
    transports to `η · spikeSign` under the tensor-product `mod 4` convention). -/
theorem spikeSign_frust_gap_eq {n : ℕ} (hn : 2 ≤ n) :
    1 - 2 * (frustPairs (nzPts n) (spikeSign n) : ℝ) /
        (((2 ^ (2 * n) - 1) * (2 ^ (2 * n - 1) - 2) : ℕ) : ℝ) =
      9 * ((2 : ℝ) ^ n - 2) / (((2 : ℝ) ^ n + 1) * ((2 : ℝ) ^ n + 2)) := by
  sorry

/-- [6] Strict asymptotic suboptimality of `spikeSign n` for all `n ≥ 12`. -/
theorem spikeSign_strictly_suboptimal_asymptotic {n : ℕ} (hn : 12 ≤ n) :
    ∃ s : PauliIdx n → ℤ, IsSignAssign s ∧
      frustPairs (nzPts n) s < frustPairs (nzPts n) (spikeSign n) := by
  sorry

/-! ============================================================================
### Pillar 2: Double Equivalence, Twin-Star Pauli-SICs & LP / Arithmetic Barriers
    (Theorems 3.2–3.3, Propositions 4.1–4.2, 11 theorems)
============================================================================ -/

/-- [7] Forward `c = 2` barrier equivalence: any uniform contextuality constant `c < 2`
    forces `Fₙ(ψ) ≥ 1 + (d - 1)² / (x² d (d + 1)) → 1 + 1/x² > 2` (`n ≥ 2`). -/
theorem pauliMoment4_ge_of_contextuality_const {n : ℕ} (hn : 2 ≤ n)
    {c x : ℝ} (hx_lo : 1 / 2 ≤ x ^ 2) (hx_pos : 0 < x) (hx_lt1 : x ≤ 1)
    (hcx : c / 2 ≤ x ^ 3 - (Real.sqrt (1 - x ^ 2)) ^ 3)
    (hCD : ∀ s : PauliIdx n → ℤ, IsSignAssign s →
      1 - 2 * (frustPairs (nzPts n) s : ℝ) /
          (((2 ^ (2 * n) - 1) * (2 ^ (2 * n - 1) - 2) : ℕ) : ℝ) ≤
        c / Real.sqrt ((2 : ℝ) ^ n))
    {ψ : QState n} (hunit : IsUnitState ψ) :
    let d : ℝ := (2 : ℝ) ^ n
    1 + (d - 1) ^ 2 / (x ^ 2 * d * (d + 1)) ≤ pauliMoment4 n ψ := by
  sorry

/-- [8] Quantitative linear `Fₙ → αₙ` stability (`Fₙ* → 2 ⇒ αₙ* → 1`, all `n ≥ 1`). -/
theorem pauliAlpha_ge_of_pauliMoment4 {n : ℕ} (hn : 1 ≤ n) {ψ : QState n} (hunit : IsUnitState ψ) :
    let d : ℝ := (2 : ℝ) ^ n
    Real.sqrt ((d - 1) / d) -
        ((d + 1) / (2 * Real.sqrt (d * (d - 1)))) * (pauliMoment4 n ψ - 2 * d / (d + 1)) ≤
      pauliAlpha ψ := by
  sorry

/-- [9] Quantitative linear `cₙ → αₙ` converse (`cₙ* → 2 ⇒ αₙ* → 1`, all `n ≥ 2`): extracts a unit
    state satisfying `√((d - 1) / d) · (d + 2) / (2 √(d (d + 1))) · cₙ(s) ≤ pauliAlpha ψ`
    (with `cₙ(s) = √d (1 - 2 ρₙ(s))`, prefactor tending to `1 / 2`). -/
theorem exists_unit_state_pauliAlpha_ge_of_frustPairs {n : ℕ} (hn : 2 ≤ n)
    {s : PauliIdx n → ℤ} (hs : IsSignAssign s) :
    let d : ℝ := (2 : ℝ) ^ n
    let L : ℝ := (((2 ^ (2 * n) - 1) * (2 ^ (2 * n - 1) - 2) : ℕ) : ℝ)
    ∃ ψ : QState n, IsUnitState ψ ∧
      Real.sqrt ((d - 1) / d) * ((d + 2) / (2 * Real.sqrt (d + 1))) *
        (1 - 2 * (frustPairs (nzPts n) s : ℝ) / L) ≤ pauliAlpha ψ := by
  sorry

/-- [10] Three-line cubic-trace exclusion of complex Pauli-SICs: for every `n ≥ 2, n ≠ 3`,
    `2 d / (d + 1) < pauliMoment4 n ψ`. -/
theorem no_pauli_sic_via_cubic_trace {n : ℕ} (hn : 2 ≤ n) (hn3 : n ≠ 3)
    {ψ : QState n} (hunit : IsUnitState ψ) :
    2 * (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1) < pauliMoment4 n ψ := by
  sorry

/-- [11] Universal general-`n` real-state lower bound `3 d / (d + 2) ≤ pauliMoment4 n ψ` (`n ≥ 1`;
    strictly exceeded for every fixed `n ≥ 2, n ≠ 4` by `no_real_pauli_sic_all`). -/
theorem pauliMoment4_real_state_ge {n : ℕ} (hn : 1 ≤ n) {ψ : QState n}
    (hunit : IsUnitState ψ) (hreal : ∀ x : F2 n, (ψ x).im = 0) :
    3 * (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 2) ≤ pauliMoment4 n ψ := by
  sorry

/-- [12] Real Pauli-SIC exclusion theorem: for every `m ≥ 2, m ≠ 4`,
    `3 D / (D + 2) < pauliMoment4 m φ` for every real unit state `φ`
    (attainability at `m ∈ {1, 4}` is outside `Challenge.lean`). -/
theorem no_real_pauli_sic_all {m : ℕ} (hm : 2 ≤ m) (hm4 : m ≠ 4)
    {φ : QState m} (hunit : IsUnitState φ) (hreal : ∀ x : F2 m, (φ x).im = 0) :
    3 * (2 : ℝ) ^ m / ((2 : ℝ) ^ m + 2) < pauliMoment4 m φ := by
  sorry

/-- [13] Exact symplectic WHT self-duality of `qSIC`: `sympWHT (qSIC n) r = 2ⁿ * qSIC n r`. -/
theorem sympWHT_qSIC_eq (n : ℕ) (r : PauliIdx n) :
    sympWHT (qSIC n) r = (2 : ℝ) ^ n * qSIC n r := by
  sorry

/-- [14] Sign-blind Delsarte power-positivity barrier: `0 ≤ sympWHT ((qSIC n)^k) r` for all `n, k, r`. -/
theorem sympWHT_qSIC_pow_nonneg (n k : ℕ) (r : PauliIdx n) :
    0 ≤ sympWHT (fun p : PauliIdx n => (qSIC n p) ^ k) r := by
  sorry

/-- [15] `qSIC n` saturates the exact Welch/SIC fourth moment `2 d / (d + 1)`. -/
theorem qSIC_moment4_eq_welch (n : ℕ) :
    ((2 : ℝ) ^ n) ^ 2 * ∑ p : PauliIdx n, (qSIC n p) ^ 2 =
      2 * (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1) := by
  sorry

/-- [16] Gaussian-integer congruence `(S(σ) + I) / 2 ∈ M_d(ℤ[i])` for all `n ≥ 2`. -/
theorem signMat_add_id_half_gaussInt {n : ℕ} (hn : 2 ≤ n) {σ : PauliIdx n → ℝ}
    (h0 : σ 0 = 0) (hpm : ∀ p : PauliIdx n, p ≠ 0 → σ p = 1 ∨ σ p = -1)
    (x y : F2 n) :
    ∃ g : GaussianInt, pauliExpand σ x y + matId n x y =
      2 * ((g.re : ℂ) + (g.im : ℂ) * Complex.I) := by
  sorry

/-- [17] Finite-dimensional IPR estimate `(I₂(ψ) - 2 d/(d+1))² ≤ (d - 1)(Fₙ(ψ) - 2 d/(d+1))`
    (implying `I₂(ψ) → 2` whenever the Welch surplus is `o(1/d)`). -/
theorem compBasisIPR_sub_welch_sq_le {n : ℕ} {ψ : QState n} (hunit : IsUnitState ψ) :
    let d : ℝ := (2 : ℝ) ^ n
    (compBasisIPR ψ - 2 * d / (d + 1)) ^ 2 ≤
      (d - 1) * (pauliMoment4 n ψ - 2 * d / (d + 1)) := by
  sorry

/-! ============================================================================
### Pillar 3: Characteristic-2 Gowers-`U³`, Complex-Symmetric Duality,
    3B Quartic Sandwich, Fermat Rigidity & `R_{4m}`-PPT Core (Theorems 4.3 & 4.5, 9 theorems)
============================================================================ -/

/-- [18] Exact positive-definite characteristic-2 Gowers-`U³` Welch-surplus decomposition (`n ≥ 1`). -/
theorem pauliMoment4_sub_welch_eq_gowers {n : ℕ} (hn : 1 ≤ n) {ψ : QState n} (hunit : IsUnitState ψ) :
    let d : ℝ := (2 : ℝ) ^ n
    let S : Finset (F2 n) := Finset.univ.erase 0
    let r0 : ℝ := probAutocorr ψ 0
    pauliMoment4 n ψ - 2 * d / (d + 1) =
      (d * (d + 1) / (d - 1)) * (r0 - 2 / (d + 1)) ^ 2 +
      2 * d * ∑ a ∈ S, (probAutocorr ψ a - (1 - r0) / (d - 1)) ^ 2 +
      d * ∑ a ∈ S, (sqOverlap ψ a) ^ 2 +
      d * ∑ a ∈ S, ∑ u ∈ S.erase a, (gowersBox ψ a u) ^ 2 := by
  sorry

/-- [19] Characteristic-2 single-coset Welch lower bound: at `r₀ = 2 / (d + 1)`,
    `2 d (d - 17) / (d + 1)² ≤ indivCosetReEnergy ψ` (`n ≥ 1`; lower bound tends to `2` as `n → ∞`). -/
theorem indivCosetReEnergy_ge_welch_floor {n : ℕ} (hn : 1 ≤ n) {ψ : QState n}
    (hunit : IsUnitState ψ) (hr0 : probAutocorr ψ 0 = 2 / ((2 : ℝ) ^ n + 1)) :
    let d : ℝ := (2 : ℝ) ^ n
    2 * d * (d - 17) / (d + 1) ^ 2 ≤ indivCosetReEnergy ψ := by
  sorry

/-- [20] Exact complex-symmetric Parseval flatness identity:
    `∑_{Q₀(p)=0} (w_p(ψ) - 2 / (d + 1))² = pauliMoment4 n ψ - 2 d / (d + 1)`. -/
theorem sum_symPauliNormSq_sub_ideal_sq {n : ℕ} {ψ : QState n} (hunit : IsUnitState ψ) :
    let d : ℝ := (2 : ℝ) ^ n
    ∑ p ∈ symPts n, (symPauliNormSq ψ p - 2 / (d + 1)) ^ 2 =
      pauliMoment4 n ψ - 2 * d / (d + 1) := by
  sorry

/-- [21] Takagi complex-symmetric flatness lower bound:
    `(4 d / (d + 1)) (1 - α̃ₙ(ψ)) ≤ pauliMoment4 n ψ - 2 d / (d + 1)`. -/
theorem pauliMoment4_sub_welch_ge_symPauliAlpha {n : ℕ} {ψ : QState n} (hunit : IsUnitState ψ) :
    let d : ℝ := (2 : ℝ) ^ n
    (4 * d / (d + 1)) * (1 - symPauliAlpha ψ) ≤ pauliMoment4 n ψ - 2 * d / (d + 1) := by
  sorry

/-- [22] Path 3B quartic trace sandwich (lower half): `(αₙ(ψ))⁴ ≤ Tr(S(σ)⁴) / T₂²` (`n ≥ 1`). -/
theorem pauliAlpha_pow_four_le_signMat_fourth {n : ℕ} (hn : 1 ≤ n)
    {ψ : QState n} (hunit : IsUnitState ψ) :
    let d : ℝ := (2 : ℝ) ^ n
    let T2 : ℝ := d * (d ^ 2 - 1)
    ∃ σ : PauliIdx n → ℝ, σ 0 = 0 ∧ (∀ p : PauliIdx n, p ≠ 0 → σ p = 1 ∨ σ p = -1) ∧
      (pauliAlpha ψ) ^ 4 ≤
        (matTr (matMul (matMul (pauliExpand σ) (pauliExpand σ))
                       (matMul (pauliExpand σ) (pauliExpand σ)))).re / T2 ^ 2 := by
  sorry

/-- [23] Path 3B quartic trace sandwich (upper half): `Tr(S(σ)⁴) / T₂² ≤ α_max²` (`n ≥ 1`). -/
theorem signMat_fourth_le_sq_of_alpha_bound {n : ℕ} (hn : 1 ≤ n)
    {α_max : ℝ}
    (hbound : ∀ φ : QState n, IsUnitState φ → pauliAlpha φ ≤ α_max)
    {σ : PauliIdx n → ℝ} (h0 : σ 0 = 0)
    (hpm : ∀ p : PauliIdx n, p ≠ 0 → σ p = 1 ∨ σ p = -1) :
    let d : ℝ := (2 : ℝ) ^ n
    let T2 : ℝ := d * (d ^ 2 - 1)
    let S := pauliExpand σ
    (matTr (matMul (matMul S S) (matMul S S))).re / T2 ^ 2 ≤ α_max ^ 2 := by
  sorry

/-- [24] Fermat two-squares `ℤ₄`-rigidity core: `R² + I² = 4ᵐ` admits only axis solutions. -/
theorem int_sq_add_sq_eq_pow_four :
    ∀ (m : ℕ) (R I : ℤ), R ^ 2 + I ^ 2 = (4 : ℤ) ^ m →
      ((R = (2 : ℤ) ^ m ∨ R = -((2 : ℤ) ^ m)) ∧ I = 0) ∨
      (R = 0 ∧ (I = (2 : ℤ) ^ m ∨ I = -((2 : ℤ) ^ m))) := by
  sorry

/-- [25] Universal general-`t = 4m` `O^ε(2s, 2)` stabilizer evaluation ratio (`s ≥ 1, ε = ±1, d ≥ 0`). -/
theorem orthProjCoeff_sum_eq_stabilizer_ratio {s : ℕ} (hs : 1 ≤ s) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {d : ℝ} (hd : 0 ≤ d) :
    ∑ j ∈ Finset.range (wittIdx s ε + 1), orthProjCoeff s ε d j =
      ∏ i ∈ Finset.range (wittIdx s ε), ((d - (2 : ℝ) ^ i) / (d + (2 : ℝ) ^ (2 * s - 2 - i))) := by
  sorry

/-- [26] Permanent `t = 4m ≥ 16` sign flip: `0 < c2Coeff m r = C₂^exact(4m, 2r)` for all `m ≥ 4`
    and `1 ≤ r ≤ 2m - 1` (exact Arf term `2^{4m-3} - ε 2^{2m-2}` for both `ε = (-1)^{m+r} = ±1`). -/
theorem c2_cancellation_pos_ge_16 {m r : ℕ} (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m - 1) :
    0 < c2Coeff m r := by
  sorry

/-! ============================================================================
### Pillar 4: Pauli-Slicing Renormalization, Finite-Dimensional Lower Bounds Converging to
    `17 / 8 > 2` for Structured Slices, Twisted Autocorrelation Identities & Indefinite
    `(1, 1)`-Spread (Theorems 5.1, 5.2, 5.4, 5.8, 14 theorems)
============================================================================ -/

/-- [27] Universal Cauchy–Schwarz `C`-excess floor `2 - 1 / (2ᵐ + 1) + C(φ₁, φ₂) ≤ 𝒥ₘ(φ₁, φ₂)`. -/
theorem twoStateJ_ge_two_sub_inv_add_overlap {m : ℕ} {φ₁ φ₂ : QState m}
    (h1 : IsUnitState φ₁) (h2 : IsUnitState φ₂) :
    2 - 1 / ((2 : ℝ) ^ m + 1) + pauliSupportOverlap φ₁ φ₂ ≤ twoStateJ φ₁ φ₂ := by
  sorry

/-- [28] Exact complex-symmetric self-duality of `𝒥ₘ` on `symPts m` (`Q₀(p) = 0`). -/
theorem twoStateJ_eq_dual_symPauli {m : ℕ} (φ₁ φ₂ : QState m) :
    twoStateJ φ₁ φ₂ =
      (1 / 8 : ℝ) * ∑ p ∈ symPts m, (symPauliNormSq φ₁ p + symPauliNormSq φ₂ p) ^ 2 +
      ∑ p ∈ symPts m, symPauliNormSq φ₁ p * symPauliNormSq φ₂ p := by
  sorry

/-- [29] Exact positive-definite `k = 1` Pauli-slicing renormalization identity (`n = m + 1`). -/
theorem pauliMoment4_slicing_identity {m : ℕ} {ψ : QState (m + 1)}
    {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) {φ₀ φ₁ : QState m}
    (h0 : slice0 ψ = ((Real.sqrt w₀ : ℝ) : ℂ) • φ₀)
    (h1 : slice1 ψ = ((Real.sqrt w₁ : ℝ) : ℂ) • φ₁) :
    pauliMoment4 (m + 1) ψ =
      2 * w₀ ^ 4 * pauliMoment4 m φ₀ + 2 * w₁ ^ 4 * pauliMoment4 m φ₁ +
      20 * w₀ ^ 2 * w₁ ^ 2 * pauliOverlap4 φ₀ φ₁ +
      8 * w₀ ^ 2 * w₁ ^ 2 * pauliCrossPhaseTerm φ₀ φ₁ := by
  sorry

/-- [30] Existential lower-bound reduction: for every `(m+1)`-qubit unit state `ψ`, there exist
    `m`-qubit unit states `φ₀, φ₁` satisfying `(1 - 1 / √(2^{m+1} + 1))⁴ · 𝒥ₘ(φ₀, φ₁) ≤ F_{m+1}(ψ)`
    (constructed in the proof via Clifford conjugation to `Z₀` and `k = 1` slicing). -/
theorem pauliMoment4_ge_twoStateJ_universal {m : ℕ} {ψ : QState (m + 1)} (hunit : IsUnitState ψ) :
    ∃ φ₀ φ₁ : QState m, IsUnitState φ₀ ∧ IsUnitState φ₁ ∧
      (1 - 1 / Real.sqrt ((2 : ℝ) ^ (m + 1) + 1)) ^ 4 * twoStateJ φ₀ φ₁ ≤
        pauliMoment4 (m + 1) ψ := by
  sorry

/-- [31] Finite-dimensional lower bound converging to `17 / 8 = 2.125 > 2` as `m → ∞` when at least
    one unit slice has unit complex-symmetric Pauli weight (`∃ p, symPauliNormSq φ p = 1`, `m ≥ 2`). -/
theorem twoStateJ_ge_seventeen_eighths_of_real {m : ℕ} (hm : 2 ≤ m) {φ₁ φ₂ : QState m}
    (h1 : IsUnitState φ₁) (h2 : IsUnitState φ₂)
    (hreal : ∃ p : PauliIdx m, symPauliNormSq φ₁ p = 1 ∨ symPauliNormSq φ₂ p = 1) :
    let D : ℝ := (2 : ℝ) ^ m
    17 / 8 - (16 * D - 18) / (8 * (D - 1) * (D + 2)) ≤ twoStateJ φ₁ φ₂ := by
  sorry

/-- [32] Strict separation `2 < 𝒥ₘ(φ₁, φ₂)` for all `m ≥ 4` when at least one unit slice has unit
    complex-symmetric Pauli weight (`∃ p, symPauliNormSq φ p = 1`). -/
theorem twoStateJ_gt_two_of_real {m : ℕ} (hm : 4 ≤ m) {φ₁ φ₂ : QState m}
    (h1 : IsUnitState φ₁) (h2 : IsUnitState φ₂)
    (hreal : ∃ p : PauliIdx m, symPauliNormSq φ₁ p = 1 ∨ symPauliNormSq φ₂ p = 1) :
    2 < twoStateJ φ₁ φ₂ := by
  sorry

/-- [33] Finite-dimensional lower bound converging to `17 / 8 = 2.125 > 2` as `m → ∞` when at least
    one unit slice has a non-identity Pauli stabilizer (`∃ q ≠ 0, c_q(φ)² = 1`, `m ≥ 2`). -/
theorem twoStateJ_ge_seventeen_eighths_of_stabilizer {m : ℕ} (hm : 2 ≤ m) {φ₁ φ₂ : QState m}
    (h1 : IsUnitState φ₁) (h2 : IsUnitState φ₂)
    (hstab : ∃ q : PauliIdx m, q ≠ 0 ∧
      ((innerProd φ₁ (pauliApply q φ₁)).re ^ 2 = 1 ∨ (innerProd φ₂ (pauliApply q φ₂)).re ^ 2 = 1)) :
    let D : ℝ := (2 : ℝ) ^ m
    17 / 8 - (12 * D - 17) / (8 * (D ^ 2 - 2)) ≤ twoStateJ φ₁ φ₂ := by
  sorry

/-- [34] Strict separation `2 < 𝒥ₘ(φ₁, φ₂)` for all `m ≥ 4` when at least one unit slice has a
    non-identity Pauli stabilizer (`∃ q ≠ 0, c_q(φ)² = 1`). -/
theorem twoStateJ_gt_two_of_stabilizer {m : ℕ} (hm : 4 ≤ m) {φ₁ φ₂ : QState m}
    (h1 : IsUnitState φ₁) (h2 : IsUnitState φ₂)
    (hstab : ∃ q : PauliIdx m, q ≠ 0 ∧
      ((innerProd φ₁ (pauliApply q φ₁)).re ^ 2 = 1 ∨ (innerProd φ₂ (pauliApply q φ₂)).re ^ 2 = 1)) :
    2 < twoStateJ φ₁ φ₂ := by
  sorry

/-- [35] Closed-form arbitrary additive-subgroup excess bound `2 + S_H² / (2 (|H| - 1)) - (1 + S_H) / D ≤ 𝒥ₘ`. -/
theorem twoStateJ_ge_two_add_subspace_gap {m : ℕ} {φ₁ φ₂ : QState m}
    (h1 : IsUnitState φ₁) (h2 : IsUnitState φ₂)
    (H : Finset (PauliIdx m)) (h0 : (0 : PauliIdx m) ∈ H)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H)
    (hK_gt : 1 < H.card) (hK_lt : H.card < (2 ^ m) ^ 2) :
    let D : ℝ := (2 : ℝ) ^ m
    let K : ℝ := (H.card : ℝ)
    let SH : ℝ := (∑ q ∈ H.erase 0,
      ((innerProd φ₁ (pauliApply q φ₁)).re ^ 2 + (innerProd φ₂ (pauliApply q φ₂)).re ^ 2)) / 2
    2 + SH ^ 2 / (2 * (K - 1)) - (1 + SH) / D ≤ twoStateJ φ₁ φ₂ := by
  sorry

/-- [36] `k`-stabilizer subgroup bound `2 + (|H| - 1) / 8 - |H| / 2ᵐ ≤ 𝒥ₘ(φ₁, φ₂)`. -/
theorem twoStateJ_ge_of_k_stabilizers {m : ℕ} {φ₁ φ₂ : QState m}
    (h1 : IsUnitState φ₁) (h2 : IsUnitState φ₂)
    (H : Finset (PauliIdx m)) (h0 : (0 : PauliIdx m) ∈ H)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H)
    (hK_gt : 1 < H.card) (hK_lt : H.card < (2 ^ m) ^ 2)
    (hstab : (∀ q ∈ H, (innerProd φ₁ (pauliApply q φ₁)).re ^ 2 = 1) ∨
             (∀ q ∈ H, (innerProd φ₂ (pauliApply q φ₂)).re ^ 2 = 1)) :
    let D : ℝ := (2 : ℝ) ^ m
    let K : ℝ := (H.card : ℝ)
    2 + (K - 1) / 8 - K / D ≤ twoStateJ φ₁ φ₂ := by
  sorry

/-- [37] Twisted Autocorrelation Identity I (self-dual multiplicative-derivative equation). -/
theorem crossPauli_selfDual_deriv {m : ℕ} (φ₁ φ₂ : QState m) (s h : PauliIdx m) :
    ∑ p : PauliIdx m,
        (sympSign p s : ℂ) * pauliPhase p h *
          innerProd φ₁ (pauliApply p φ₂) * innerProd φ₁ (pauliApply (p + h) φ₂) =
      (2 : ℂ) ^ m * pauliPhase s h *
        innerProd φ₁ (pauliApply s φ₂) * innerProd φ₁ (pauliApply (s + h) φ₂) := by
  sorry

/-- [38] Twisted Autocorrelation Identity II (outer-product equation). -/
theorem crossPauli_autocorr_outer {m : ℕ} (φ₁ φ₂ : QState m) (s h : PauliIdx m) :
    ∑ p : PauliIdx m,
        (sympSign p s : ℂ) * pauliPhase p h *
          star (innerProd φ₁ (pauliApply p φ₂)) * innerProd φ₁ (pauliApply (p + h) φ₂) =
      (2 : ℂ) ^ m * pauliPhase s h *
        innerProd φ₁ (pauliApply s φ₁) * innerProd φ₂ (pauliApply (s + h) φ₂) := by
  sorry

/-- [39] Theorem 5.8(i) — Matrix-free indefinite `(1, 1)`-spread reduction (exact Lean numerator
    `4 (1 - γ²)³` matching eq. (5.20) in `paper/main.tex`, all `m ≥ 1`). -/
theorem twoState_indefiniteSpread_ge {m : ℕ} (hm : 1 ≤ m) {φ₁ φ₂ : QState m}
    (h1 : IsUnitState φ₁) (h2 : IsUnitState φ₂) :
    let D : ℝ := (2 : ℝ) ^ m
    let T2 : ℝ := D * (D ^ 2 - 1)
    let F1 := pauliMoment4 m φ₁
    let F2 := pauliMoment4 m φ₂
    let C := pauliSupportOverlap φ₁ φ₂
    let g2 := Complex.normSq (innerProd φ₁ φ₂)
    ∃ τ : PauliIdx m → ℝ, τ 0 = 0 ∧ (∀ r : PauliIdx m, r ≠ 0 → τ r = 1 ∨ τ r = -1) ∧
      (((innerProd φ₁ (matApply (pauliExpand τ) φ₁)).re -
        (innerProd φ₂ (matApply (pauliExpand τ) φ₂)).re) ^ 2 / (2 * T2)) *
        ((F1 + F2 - 2) + 6 * C + 4 * (Real.sqrt (F1 - 1) + Real.sqrt (F2 - 1)) * Real.sqrt C) ≥
        (D ^ 2 / (D ^ 2 - 1)) * (4 * (1 - g2) ^ 3) := by
  sorry

/-- [40] Theorem 5.8(i) — Spectral spread upper bound from the all-distinct-pairs bulk-eigenvalue
    floor `c₀` (requires the floor after removing every pair of distinct indices `i_max ≠ i_min`,
    all `m ≥ 1`). -/
theorem twoState_indefiniteSpread_le_of_bulkFloor {m : ℕ} (hm : 1 ≤ m)
    {τ : PauliIdx m → ℝ} (h0 : τ 0 = 0)
    (hpm : ∀ r : PauliIdx m, r ≠ 0 → τ r = 1 ∨ τ r = -1)
    {c₀ : ℝ}
    (hbulk : ∀ (hM : (Matrix.of (pauliExpand τ)).IsHermitian) (i_max i_min : F2 m),
      i_max ≠ i_min →
      c₀ * ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ 2 - 1)) ≤
        ∑ j ∈ (Finset.univ.erase i_max).erase i_min, (hM.eigenvalues j) ^ 2)
    {e₁ e₂ : QState m} (h1 : IsUnitState e₁) (h2 : IsUnitState e₂) :
    let D : ℝ := (2 : ℝ) ^ m
    let T2 : ℝ := D * (D ^ 2 - 1)
    ((innerProd e₁ (matApply (pauliExpand τ) e₁)).re -
     (innerProd e₂ (matApply (pauliExpand τ) e₂)).re) ^ 2 ≤ 2 * (1 - c₀) * T2 := by
  sorry

end AsymptoticMagic.Challenge
