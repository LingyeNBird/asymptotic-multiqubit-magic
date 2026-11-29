module

public import AsymptoticMagic.Basic
import Mathlib.Tactic

/-!
# Multi-Qubit Pauli Group Infrastructure (`n`-Qubit States, Operators, Completeness & Purity)

Provides the matrix-free `n`-qubit Pauli group definitions and foundational identities
(`QState`, `innerProd`, `IsUnitState`, `PauliIdx`, `pauliPh`, `pauliApply`, `pauliPhase`,
`pauli_completeness`, `sum_normSq_pauliExpect`, `pauli_symp_self_dual`, `pauli_purity_identity`,
`sympOrth`, `sum_sympSign_submodule`, `stdBasis`, `trace_pauliApply`).
-/

@[expose] public section

namespace AsymptoticMagic

open scoped Classical

/-- `n`-qubit pure state vector `|ψ⟩ ∈ (ℂ²)^⊗n`, represented as `F2 n → ℂ`. -/
abbrev QState (n : ℕ) := F2 n → ℂ

/-- Hermitian inner product `⟨ψ | φ⟩ = ∑_x conj(ψ x) * φ x`. -/
def innerProd {n : ℕ} (ψ φ : QState n) : ℂ :=
  ∑ x : F2 n, star (ψ x) * φ x

/-- Unit-norm state condition `⟨ψ | ψ⟩ = 1`. -/
def IsUnitState {n : ℕ} (ψ : QState n) : Prop :=
  innerProd ψ ψ = 1

lemma innerProd_conj_symm {n : ℕ} (ψ φ : QState n) :
    innerProd φ ψ = star (innerProd ψ φ) := by
  simp only [innerProd, star_sum, star_mul, star_star]

lemma innerProd_add_right {n : ℕ} (ψ φ₁ φ₂ : QState n) :
    innerProd ψ (φ₁ + φ₂) = innerProd ψ φ₁ + innerProd ψ φ₂ := by
  simp only [innerProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma innerProd_sub_right {n : ℕ} (ψ φ₁ φ₂ : QState n) :
    innerProd ψ (φ₁ - φ₂) = innerProd ψ φ₁ - innerProd ψ φ₂ := by
  simp only [innerProd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma innerProd_smul_right {n : ℕ} (ψ φ : QState n) (c : ℂ) :
    innerProd ψ (c • φ) = c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma innerProd_smul_left {n : ℕ} (ψ φ : QState n) (c : ℂ) :
    innerProd (c • ψ) φ = star c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma innerProd_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (ψ : QState n) (f : ι → QState n) :
    innerProd ψ (∑ i ∈ s, f i) = ∑ i ∈ s, innerProd ψ (f i) := by
  simp only [innerProd, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma innerProd_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QState n) (φ : QState n) :
    innerProd (∑ i ∈ s, f i) φ = ∑ i ∈ s, innerProd (f i) φ := by
  simp only [innerProd, Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma innerProd_self_eq_sum_normSq {n : ℕ} (ψ : QState n) :
    innerProd ψ ψ = ((∑ x : F2 n, Complex.normSq (ψ x) : ℝ) : ℂ) := by
  simp only [innerProd, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

lemma innerProd_self_re {n : ℕ} (ψ : QState n) :
    (innerProd ψ ψ).re = ∑ x : F2 n, Complex.normSq (ψ x) := by
  rw [innerProd_self_eq_sum_normSq, Complex.ofReal_re]

lemma innerProd_self_re_nonneg {n : ℕ} (ψ : QState n) :
    0 ≤ (innerProd ψ ψ).re := by
  rw [innerProd_self_re]
  exact Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _

lemma innerProd_self_eq_zero_iff {n : ℕ} (ψ : QState n) :
    innerProd ψ ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    have hre : ∑ x : F2 n, Complex.normSq (ψ x) = 0 := by
      rw [← innerProd_self_re, h, Complex.zero_re]
    ext x
    have hx : Complex.normSq (ψ x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg (ψ y)).mp hre x
        (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp hx
  · intro h; rw [h]; simp [innerProd]

/-! ### Phase Space `𝔽₂²ⁿ` and Hermitian Involutive Pauli Operators -/

/-- Phase-space index `(a, b) ∈ 𝔽₂ⁿ × 𝔽₂ⁿ` labeling the Hermitian Pauli `P_{(a,b)} = i^(a·b) Z^b X^a`. -/
abbrev PauliIdx (n : ℕ) := F2 n × F2 n

lemma pauliIdx_add_self {n : ℕ} (p : PauliIdx n) : p + p = 0 :=
  Prod.ext (f2_add_self p.1) (f2_add_self p.2)

lemma pauliIdx_add_cancel_left {n : ℕ} (p q : PauliIdx n) : p + (p + q) = q := by
  rw [← add_assoc, pauliIdx_add_self, zero_add]

lemma pauliIdx_add_cancel_right {n : ℕ} (p q : PauliIdx n) : (p + q) + q = p := by
  rw [add_assoc, pauliIdx_add_self, add_zero]

/-- Symplectic form `ω((a,b), (c,d)) = a·d + b·c` on `𝔽₂ⁿ × 𝔽₂ⁿ`. -/
def symp {n : ℕ} (p q : PauliIdx n) : ZMod 2 :=
  dot p.1 q.2 + dot p.2 q.1

lemma symp_self {n : ℕ} (p : PauliIdx n) : symp p p = 0 := by
  simp only [symp, dot_comm p.2 p.1]
  rcases zmod2_cases (dot p.1 p.2) with h | h <;> rw [h] <;> decide

lemma symp_comm {n : ℕ} (p q : PauliIdx n) : symp p q = symp q p := by
  simp only [symp, dot_comm p.1 q.2, dot_comm p.2 q.1, add_comm]

lemma symp_add_left {n : ℕ} (p₁ p₂ q : PauliIdx n) : symp (p₁ + p₂) q = symp p₁ q + symp p₂ q := by
  simp only [symp, Prod.fst_add, Prod.snd_add, dot_add_left]
  ring

lemma symp_add_right {n : ℕ} (p q₁ q₂ : PauliIdx n) : symp p (q₁ + q₂) = symp p q₁ + symp p q₂ := by
  rw [symp_comm, symp_add_left, symp_comm q₁, symp_comm q₂]

lemma symp_zero_left {n : ℕ} (q : PauliIdx n) : symp 0 q = 0 := by
  simp [symp, dot_zero_left]

lemma symp_zero_right {n : ℕ} (p : PauliIdx n) : symp p 0 = 0 := by
  simp [symp, dot_zero_right]

lemma symp_smul_left {n : ℕ} (c : ZMod 2) (p q : PauliIdx n) : symp (c • p) q = c * symp p q := by
  rcases zmod2_cases c with rfl | rfl <;> simp [symp_zero_left]

lemma symp_smul_right {n : ℕ} (c : ZMod 2) (p q : PauliIdx n) : symp p (c • q) = c * symp p q := by
  rcases zmod2_cases c with rfl | rfl <;> simp [symp_zero_right]

lemma symp_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PauliIdx n) (q : PauliIdx n) :
    symp (∑ i ∈ s, f i) q = ∑ i ∈ s, symp (f i) q := by
  induction s using Finset.cons_induction with
  | empty => simp [symp_zero_left]
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, symp_add_left, ih]

lemma symp_sum_right {n : ℕ} {ι : Type*} (p : PauliIdx n) (s : Finset ι) (f : ι → PauliIdx n) :
    symp p (∑ i ∈ s, f i) = ∑ i ∈ s, symp p (f i) := by
  rw [symp_comm, symp_sum_left]
  refine Finset.sum_congr rfl fun i _ => symp_comm _ _

/-- Symplectic sign `(-1)^{ω(p, q)} ∈ {-1, 1}`. -/
def sympSign {n : ℕ} (p q : PauliIdx n) : ℤ :=
  if symp p q = 0 then 1 else -1

lemma sympSign_comm {n : ℕ} (p q : PauliIdx n) : sympSign p q = sympSign q p := by
  simp only [sympSign, symp_comm]

lemma sympSign_add_left {n : ℕ} (p₁ p₂ q : PauliIdx n) :
    sympSign (p₁ + p₂) q = sympSign p₁ q * sympSign p₂ q := by
  simp only [sympSign, symp_add_left]
  rcases zmod2_cases (symp p₁ q) with h1 | h1 <;> rcases zmod2_cases (symp p₂ q) with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]; decide

lemma sympSign_add_right {n : ℕ} (p q₁ q₂ : PauliIdx n) :
    sympSign p (q₁ + q₂) = sympSign p q₁ * sympSign p q₂ := by
  rw [sympSign_comm, sympSign_add_left, sympSign_comm q₁, sympSign_comm q₂]

/-- Phase factor `i^{a·b}` ensuring `P_{(a,b)} = i^{a·b} Z^b X^a` is Hermitian and involutive. -/
def pauliPh {n : ℕ} (p : PauliIdx n) : ℂ :=
  if dot p.1 p.2 = 0 then 1 else Complex.I

lemma pauliPh_normSq {n : ℕ} (p : PauliIdx n) : Complex.normSq (pauliPh p) = 1 := by
  simp only [pauliPh]; split_ifs <;> simp [Complex.normSq_I]

lemma pauliPh_mul_star {n : ℕ} (p : PauliIdx n) : star (pauliPh p) * pauliPh p = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, pauliPh_normSq]; simp

lemma pauliPh_sq {n : ℕ} (p : PauliIdx n) : pauliPh p * pauliPh p = (chi p.2 p.1 : ℂ) := by
  simp only [pauliPh, chi, dot_comm p.2 p.1]
  split_ifs <;> simp

lemma pauliPh_mul_chi {n : ℕ} (p : PauliIdx n) :
    pauliPh p * (chi p.2 p.1 : ℂ) = star (pauliPh p) := by
  simp only [pauliPh, chi, dot_comm p.2 p.1]
  split_ifs <;> simp

/-- Action of the Hermitian involutive Pauli operator `P_{(a,b)}` on `ψ : QState n`. -/
def pauliApply {n : ℕ} (p : PauliIdx n) (ψ : QState n) : QState n :=
  fun x => pauliPh p * (chi p.2 x : ℂ) * ψ (x + p.1)

lemma pauliApply_zero {n : ℕ} (ψ : QState n) : pauliApply 0 ψ = ψ := by
  ext x; simp [pauliApply, pauliPh, dot_zero_left, chi_zero_left]

lemma pauliApply_add {n : ℕ} (p : PauliIdx n) (ψ φ : QState n) :
    pauliApply p (ψ + φ) = pauliApply p ψ + pauliApply p φ := by
  ext x; simp [pauliApply, mul_add]

lemma pauliApply_smul {n : ℕ} (p : PauliIdx n) (c : ℂ) (ψ : QState n) :
    pauliApply p (c • ψ) = c • pauliApply p ψ := by
  ext x; simp [pauliApply]; ring

/-- Every Pauli operator is an involution: `P_p² = I`. -/
lemma pauliApply_invol {n : ℕ} (p : PauliIdx n) (ψ : QState n) :
    pauliApply p (pauliApply p ψ) = ψ := by
  ext x
  simp only [pauliApply, f2_add_cancel_right, chi_add_right]
  have hsq : (chi p.2 x : ℂ) * (chi p.2 x : ℂ) = 1 := by
    rw [← Int.cast_mul, chi_mul_self, Int.cast_one]
  calc pauliPh p * (chi p.2 x : ℂ) * (pauliPh p * ((chi p.2 x * chi p.2 p.1 : ℤ) : ℂ) * ψ x)
      = (pauliPh p * pauliPh p) * (chi p.2 p.1 : ℂ) * ((chi p.2 x : ℂ) * (chi p.2 x : ℂ)) * ψ x := by
        push_cast; ring
    _ = (chi p.2 p.1 : ℂ) * (chi p.2 p.1 : ℂ) * 1 * ψ x := by rw [pauliPh_sq, hsq]
    _ = ψ x := by rw [← Int.cast_mul, chi_mul_self]; simp

/-- Every Pauli operator is Hermitian: `⟨φ | P_p ψ⟩ = ⟨P_p φ | ψ⟩`. -/
lemma innerProd_pauliApply_right {n : ℕ} (p : PauliIdx n) (φ ψ : QState n) :
    innerProd φ (pauliApply p ψ) = innerProd (pauliApply p φ) ψ := by
  simp only [innerProd, pauliApply]
  refine Fintype.sum_equiv (Equiv.addRight p.1) _ _ fun x => ?_
  change star (φ x) * (pauliPh p * (chi p.2 x : ℂ) * ψ (x + p.1)) =
    star (pauliPh p * (chi p.2 (x + p.1) : ℂ) * φ ((x + p.1) + p.1)) * ψ (x + p.1)
  rw [f2_add_cancel_right, star_mul, star_mul]
  have hchi_star : star (chi p.2 (x + p.1) : ℂ) = (chi p.2 x : ℂ) * (chi p.2 p.1 : ℂ) := by
    rw [chi_add_right]; push_cast; simp
  rw [hchi_star]
  have hph := pauliPh_mul_chi p
  have hchi2 : (chi p.2 p.1 : ℂ) * (chi p.2 p.1 : ℂ) = 1 := by
    rw [← Int.cast_mul, chi_mul_self, Int.cast_one]
  calc star (φ x) * (pauliPh p * (chi p.2 x : ℂ) * ψ (x + p.1))
      = star (φ x) * (pauliPh p * (chi p.2 p.1 : ℂ)) * (chi p.2 p.1 : ℂ) * (chi p.2 x : ℂ) * ψ (x + p.1) := by
        calc star (φ x) * (pauliPh p * (chi p.2 x : ℂ) * ψ (x + p.1))
            = star (φ x) * pauliPh p * ((chi p.2 p.1 : ℂ) * (chi p.2 p.1 : ℂ)) * (chi p.2 x : ℂ) * ψ (x + p.1) := by
              rw [hchi2]; ring
          _ = _ := by ring
    _ = star (φ x) * star (pauliPh p) * (chi p.2 p.1 : ℂ) * (chi p.2 x : ℂ) * ψ (x + p.1) := by rw [hph]
    _ = star (φ x) * ((chi p.2 x : ℂ) * (chi p.2 p.1 : ℂ) * star (pauliPh p)) * ψ (x + p.1) := by ring

/-- Every Pauli operator is unitary: `⟨P_p φ | P_p ψ⟩ = ⟨φ | ψ⟩`. -/
lemma innerProd_pauliApply_both {n : ℕ} (p : PauliIdx n) (φ ψ : QState n) :
    innerProd (pauliApply p φ) (pauliApply p ψ) = innerProd φ ψ := by
  rw [← innerProd_pauliApply_right, pauliApply_invol]

/-- Composition phase `pauliPhase p q ∈ {±1, ±i}` such that `P_p P_q = pauliPhase p q • P_{p+q}`. -/
def pauliPhase {n : ℕ} (p q : PauliIdx n) : ℂ :=
  pauliPh p * pauliPh q * (chi q.2 p.1 : ℂ) * star (pauliPh (p + q))

lemma pauliPhase_normSq {n : ℕ} (p q : PauliIdx n) : Complex.normSq (pauliPhase p q) = 1 := by
  have hchi : Complex.normSq (chi q.2 p.1 : ℂ) = 1 := by
    rcases chi_eq_one_or_neg_one q.2 p.1 with h | h <;> simp [h]
  simp only [pauliPhase, map_mul, pauliPh_normSq, hchi, Complex.star_def, Complex.normSq_conj, mul_one]

lemma pauliPhase_ne_zero {n : ℕ} (p q : PauliIdx n) : pauliPhase p q ≠ 0 := by
  intro h
  have := pauliPhase_normSq p q
  rw [h, map_zero] at this
  norm_num at this

lemma pauliPhase_zero_left {n : ℕ} (q : PauliIdx n) : pauliPhase 0 q = 1 := by
  simp only [pauliPhase, zero_add, pauliPh, Prod.fst_zero, Prod.snd_zero, dot_zero_left,
    ↓reduceIte, one_mul, chi_zero_right, Int.cast_one, mul_one]
  rw [mul_comm]; exact pauliPh_mul_star q

lemma pauliPhase_zero_right {n : ℕ} (p : PauliIdx n) : pauliPhase p 0 = 1 := by
  simp only [pauliPhase, add_zero, pauliPh, Prod.fst_zero, Prod.snd_zero, dot_zero_right,
    ↓reduceIte, mul_one, chi_zero_left, Int.cast_one]
  rw [mul_comm]; exact pauliPh_mul_star p

lemma pauliPhase_self {n : ℕ} (p : PauliIdx n) : pauliPhase p p = 1 := by
  simp only [pauliPhase, pauliIdx_add_self]
  have h0 : pauliPh (0 : PauliIdx n) = 1 := by simp [pauliPh, dot_zero_left]
  rw [h0, star_one, mul_one, pauliPh_sq, ← Int.cast_mul, chi_mul_self, Int.cast_one]

lemma pauliApply_comp {n : ℕ} (p q : PauliIdx n) (ψ : QState n) :
    pauliApply p (pauliApply q ψ) = pauliPhase p q • pauliApply (p + q) ψ := by
  ext x
  simp only [pauliApply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, pauliPhase,
    chi_add_left, chi_add_right]
  have hstar := pauliPh_mul_star (p + q)
  have hassoc : x + p.1 + q.1 = x + (p.1 + q.1) := add_assoc x p.1 q.1
  rw [hassoc]
  calc pauliPh p * (chi p.2 x : ℂ) * (pauliPh q * ((chi q.2 x * chi q.2 p.1 : ℤ) : ℂ) * ψ (x + (p.1 + q.1)))
      = pauliPh p * pauliPh q * (chi q.2 p.1 : ℂ) * 1 *
          ((chi p.2 x : ℂ) * (chi q.2 x : ℂ)) * ψ (x + (p.1 + q.1)) := by push_cast; ring
    _ = pauliPh p * pauliPh q * (chi q.2 p.1 : ℂ) * (star (pauliPh (p + q)) * pauliPh (p + q)) *
          ((chi p.2 x : ℂ) * (chi q.2 x : ℂ)) * ψ (x + (p.1 + q.1)) := by rw [hstar]
    _ = pauliPh p * pauliPh q * (chi q.2 p.1 : ℂ) * star (pauliPh (p + q)) *
          (pauliPh (p + q) * ((chi p.2 x * chi q.2 x : ℤ) : ℂ) * ψ (x + (p.1 + q.1))) := by
        push_cast; ring

/-- Commutation relation: `pauliPhase p q = (-1)^{ω(p,q)} * pauliPhase q p`. -/
lemma pauliPhase_comm {n : ℕ} (p q : PauliIdx n) :
    pauliPhase p q = (sympSign p q : ℂ) * pauliPhase q p := by
  have hchi : (chi q.2 p.1 : ℂ) = (sympSign p q : ℂ) * (chi p.2 q.1 : ℂ) := by
    norm_cast
    simp only [chi, sympSign, symp, dot_comm q.2 p.1]
    rcases zmod2_cases (dot p.1 q.2) with h1 | h1 <;> rcases zmod2_cases (dot p.2 q.1) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]; decide
  simp only [pauliPhase, add_comm p q]
  rw [hchi]; ring

/-- Operator commutation law: `P_p P_q = (-1)^{ω(p,q)} P_q P_p`. -/
lemma pauliApply_comm {n : ℕ} (p q : PauliIdx n) (ψ : QState n) :
    pauliApply p (pauliApply q ψ) = (sympSign p q : ℂ) • pauliApply q (pauliApply p ψ) := by
  rw [pauliApply_comp, pauliApply_comp, add_comm p q, pauliPhase_comm, smul_smul]

/-- Explicit real/imaginary classification of `pauliPhase p q`:
    - If `symp p q = 0`: `pauliPhase p q ∈ {+1, -1}` (real integer sign).
    - If `symp p q = 1`: `(pauliPhase p q).re = 0` (purely imaginary). -/
lemma pauliPhase_re_cases {n : ℕ} (p q : PauliIdx n) :
    (symp p q = 0 → pauliPhase p q = 1 ∨ pauliPhase p q = -1) ∧
    (symp p q = 1 → (pauliPhase p q).re = 0) := by
  have hdot : dot (p + q).1 (p + q).2 = dot p.1 p.2 + dot q.1 q.2 + symp p q := by
    simp only [Prod.fst_add, Prod.snd_add, dot_add_left, dot_add_right, symp, dot_comm q.1 p.2]
    ring
  have h1 := zmod2_cases (dot p.1 p.2)
  have h2 := zmod2_cases (dot q.1 q.2)
  have h3 := chi_eq_one_or_neg_one q.2 p.1
  constructor
  · intro hs
    simp only [pauliPhase, pauliPh, hdot, hs, add_zero]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      simp [h1, h2, h3, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  · intro hs
    simp only [pauliPhase, pauliPh, hdot, hs]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      simp [h1, h2, h3, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]

/-- Pauli expectation value `⟨ψ | P_p | ψ⟩` is always real. -/
lemma innerProd_pauliApply_self_real {n : ℕ} (p : PauliIdx n) (ψ : QState n) :
    ((innerProd ψ (pauliApply p ψ)).re : ℂ) = innerProd ψ (pauliApply p ψ) := by
  have hconj : star (innerProd ψ (pauliApply p ψ)) = innerProd ψ (pauliApply p ψ) := by
    rw [← innerProd_conj_symm, innerProd_pauliApply_right]
  apply Complex.ext
  · simp
  · have him := congr_arg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

lemma innerProd_pauliApply_self_normSq {n : ℕ} (p : PauliIdx n) (ψ : QState n) :
    Complex.normSq (innerProd ψ (pauliApply p ψ)) = (innerProd ψ (pauliApply p ψ)).re ^ 2 := by
  have him : (innerProd ψ (pauliApply p ψ)).im = 0 := by
    have := congr_arg Complex.im (innerProd_pauliApply_self_real p ψ)
    simpa using this.symm
  rw [Complex.normSq_apply, him]; ring

/-! ### Pauli Completeness, Parseval, and Symplectic Self-Duality -/

/-- **Pauli Completeness Identity** (matrix-free `ρ = 2⁻ⁿ ∑_p ⟨ψ|P_p|ψ⟩ P_p`):
    for all `ψ, φ : QState n`, `∑_p ⟨ψ|P_p|ψ⟩ P_p φ = 2ⁿ ⟨ψ|φ⟩ ψ`. -/
lemma pauli_completeness {n : ℕ} (ψ φ : QState n) :
    ∑ p : PauliIdx n, innerProd ψ (pauliApply p ψ) • pauliApply p φ =
      ((2 : ℂ) ^ n * innerProd ψ φ) • ψ := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, innerProd, pauliApply,
    Fintype.sum_prod_type]
  -- Swap sum over `b` inside sum over `y`!
  have hinner : ∀ a : F2 n,
      (∑ b : F2 n, (∑ y : F2 n, star (ψ y) * (pauliPh (a, b) * (chi b y : ℂ) * ψ (y + a))) *
        (pauliPh (a, b) * (chi b x : ℂ) * φ (x + a))) =
      (2 : ℂ) ^ n * star (ψ (x + a)) * φ (x + a) * ψ x := by
    intro a
    calc ∑ b : F2 n, (∑ y : F2 n, star (ψ y) * (pauliPh (a, b) * (chi b y : ℂ) * ψ (y + a))) *
            (pauliPh (a, b) * (chi b x : ℂ) * φ (x + a))
        = ∑ b : F2 n, ∑ y : F2 n,
            (chi b (x + y + a) : ℂ) * (star (ψ y) * ψ (y + a) * φ (x + a)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hsq := pauliPh_sq (a, b)
          have hchi : (chi b (x + y + a) : ℂ) =
              (chi b x : ℂ) * (chi b y : ℂ) * (chi b a : ℂ) := by
            rw [chi_add_right, chi_add_right]; push_cast; ring
          rw [hchi]
          calc star (ψ y) * (pauliPh (a, b) * (chi b y : ℂ) * ψ (y + a)) *
                (pauliPh (a, b) * (chi b x : ℂ) * φ (x + a))
              = (pauliPh (a, b) * pauliPh (a, b)) * ((chi b x : ℂ) * (chi b y : ℂ)) *
                  (star (ψ y) * ψ (y + a) * φ (x + a)) := by ring
            _ = (chi b a : ℂ) * ((chi b x : ℂ) * (chi b y : ℂ)) *
                  (star (ψ y) * ψ (y + a) * φ (x + a)) := by rw [hsq]
            _ = _ := by ring
      _ = ∑ y : F2 n, (∑ b : F2 n, (chi b (x + y + a) : ℂ)) * (star (ψ y) * ψ (y + a) * φ (x + a)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      _ = ∑ y : F2 n, if y = x + a then (2 : ℂ) ^ n * (star (ψ y) * ψ (y + a) * φ (x + a)) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Int.cast_sum, sum_chi]
          have hiff : x + y + a = 0 ↔ y = x + a := by
            constructor
            · intro h
              have h1 := congr_arg (y + ·) h
              have h2 : y + (x + y + a) = x + a := by
                rw [add_comm x y, add_assoc, ← add_assoc y y, f2_add_self, zero_add]
              rw [h2, add_zero] at h1; exact h1.symm
            · intro hy; rw [hy, f2_add_cancel_left, f2_add_self]
          by_cases h : y = x + a
          · have hxya : x + y + a = 0 := hiff.mpr h
            rw [hxya]; simp only [h, ↓reduceIte]; push_cast; rfl
          · have hxya : x + y + a ≠ 0 := fun hc => h (hiff.mp hc)
            simp only [hxya, h, ↓reduceIte, Int.cast_zero, zero_mul]
      _ = (2 : ℂ) ^ n * star (ψ (x + a)) * φ (x + a) * ψ x := by
          rw [Finset.sum_ite_eq' Finset.univ (x + a)]
          simp [f2_add_cancel_right]; ring
  simp_rw [hinner]
  calc ∑ a : F2 n, (2 : ℂ) ^ n * star (ψ (x + a)) * φ (x + a) * ψ x
      = (2 : ℂ) ^ n * (∑ a : F2 n, star (ψ (x + a)) * φ (x + a)) * ψ x := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = (2 : ℂ) ^ n * (∑ z : F2 n, star (ψ z) * φ z) * ψ x := by
        congr 2
        exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl

/-- **Pauli Parseval Identity**: `∑_p ⟨ψ|P_p|ψ⟩ ⟨φ|P_p|φ⟩ = 2ⁿ |⟨ψ|φ⟩|²`. -/
lemma pauli_parseval {n : ℕ} (ψ φ : QState n) :
    ∑ p : PauliIdx n, innerProd ψ (pauliApply p ψ) * innerProd φ (pauliApply p φ) =
      (2 : ℂ) ^ n * (Complex.normSq (innerProd ψ φ) : ℂ) := by
  have h := congr_arg (innerProd φ) (pauli_completeness ψ φ)
  rw [innerProd_sum_right, innerProd_smul_right] at h
  have h1 : (∑ p : PauliIdx n, innerProd φ (innerProd ψ (pauliApply p ψ) • pauliApply p φ)) =
      ∑ p : PauliIdx n, innerProd ψ (pauliApply p ψ) * innerProd φ (pauliApply p φ) := by
    refine Finset.sum_congr rfl fun p _ => innerProd_smul_right _ _ _
  rw [h1] at h
  rw [h, innerProd_conj_symm ψ φ, mul_assoc, Complex.star_def, Complex.mul_conj]

/-- **Special Case (`φ = ψ`)**: `∑_p |⟨ψ|P_p|ψ⟩|² = 2ⁿ` for any unit state `ψ`. -/
lemma sum_normSq_pauliExpect {n : ℕ} {ψ : QState n} (hunit : IsUnitState ψ) :
    ∑ p : PauliIdx n, Complex.normSq (innerProd ψ (pauliApply p ψ)) = (2 : ℝ) ^ n := by
  have h := pauli_parseval ψ ψ
  rw [hunit] at h
  have hre := congr_arg Complex.re h
  have hlhs : (∑ p : PauliIdx n, innerProd ψ (pauliApply p ψ) * innerProd ψ (pauliApply p ψ)).re =
      ∑ p : PauliIdx n, Complex.normSq (innerProd ψ (pauliApply p ψ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [innerProd_pauliApply_self_normSq]
    have hr := innerProd_pauliApply_self_real p ψ
    conv_lhs => rw [← hr]
    simp [sq]
  rw [hlhs] at hre
  have hrhs : ((2 : ℂ) ^ n * (Complex.normSq (1 : ℂ) : ℂ)).re = (2 : ℝ) ^ n := by
    rw [Complex.normSq_one, Complex.ofReal_one, mul_one,
      show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by norm_cast, Complex.ofReal_re]
  rw [hrhs] at hre
  exact hre

/-- **Symplectic WHT Self-Duality**: `∑_p (-1)^{ω(p,q)} |⟨ψ|P_p|ψ⟩|² = 2ⁿ |⟨ψ|P_q|ψ⟩|²`. -/
lemma pauli_symp_self_dual {n : ℕ} (ψ : QState n) (q : PauliIdx n) :
    ∑ p : PauliIdx n, (sympSign p q : ℝ) * Complex.normSq (innerProd ψ (pauliApply p ψ)) =
      (2 : ℝ) ^ n * Complex.normSq (innerProd ψ (pauliApply q ψ)) := by
  have h := pauli_parseval ψ (pauliApply q ψ)
  have hterm : ∀ p : PauliIdx n,
      innerProd (pauliApply q ψ) (pauliApply p (pauliApply q ψ)) =
        (sympSign p q : ℂ) * innerProd ψ (pauliApply p ψ) := by
    intro p
    rw [← innerProd_pauliApply_right, pauliApply_comm q p, sympSign_comm q p,
      innerProd_smul_right, pauliApply_invol]
  simp_rw [hterm] at h
  have hre := congr_arg Complex.re h
  have hlhs : (∑ p : PauliIdx n, innerProd ψ (pauliApply p ψ) *
      ((sympSign p q : ℂ) * innerProd ψ (pauliApply p ψ))).re =
      ∑ p : PauliIdx n, (sympSign p q : ℝ) * Complex.normSq (innerProd ψ (pauliApply p ψ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [innerProd_pauliApply_self_normSq]
    have hr := innerProd_pauliApply_self_real p ψ
    conv_lhs => rw [← hr]
    simp only [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hlhs] at hre
  have hrhs : ((2 : ℂ) ^ n * (Complex.normSq (innerProd ψ (pauliApply q ψ)) : ℂ)).re =
      (2 : ℝ) ^ n * Complex.normSq (innerProd ψ (pauliApply q ψ)) := by
    have : (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
    rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs] at hre
  exact hre

/-- **Purity Identity (`ρ² = ρ` in Pauli basis)**:
    `∑_p ⟨ψ|P_p|ψ⟩ * pauliPhase q p * ⟨ψ|P_{q+p}|ψ⟩ = 2ⁿ ⟨ψ|P_q|ψ⟩` for any unit state `ψ`. -/
lemma pauli_purity_identity {n : ℕ} {ψ : QState n} (hunit : IsUnitState ψ) (q : PauliIdx n) :
    ∑ p : PauliIdx n, innerProd ψ (pauliApply p ψ) * pauliPhase q p *
        innerProd ψ (pauliApply (q + p) ψ) =
      (2 : ℂ) ^ n * innerProd ψ (pauliApply q ψ) := by
  have h := congr_arg (innerProd (pauliApply q ψ)) (pauli_completeness ψ ψ)
  rw [hunit, mul_one, innerProd_sum_right, innerProd_smul_right] at h
  have hrhs : innerProd (pauliApply q ψ) ψ = innerProd ψ (pauliApply q ψ) := by
    rw [← innerProd_pauliApply_right]
  rw [hrhs] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [innerProd_smul_right, ← innerProd_pauliApply_right, pauliApply_comp, innerProd_smul_right]
  ring


/-- Symplectic orthogonal complement `H^⊥ = {p | ∀ h ∈ H, symp p h = 0}`. -/
def sympOrth {n : ℕ} (H : Submodule (ZMod 2) (PauliIdx n)) : Submodule (ZMod 2) (PauliIdx n) where
  carrier := {p : PauliIdx n | ∀ h ∈ H, symp p h = 0}
  add_mem' {p₁ p₂} h₁ h₂ h hh := by rw [symp_add_left, h₁ h hh, h₂ h hh, add_zero]
  zero_mem' h _ := symp_zero_left h
  smul_mem' c p hp h hh := by
    rcases zmod2_cases c with rfl | rfl
    · simp [symp_zero_left]
    · simpa using hp h hh

lemma mem_sympOrth_iff {n : ℕ} {H : Submodule (ZMod 2) (PauliIdx n)} {p : PauliIdx n} :
    p ∈ sympOrth H ↔ ∀ h ∈ H, symp p h = 0 := Iff.rfl

/-- Symplectic character sum over a subspace `H ≤ PauliIdx n`. -/
lemma sum_sympSign_submodule {n : ℕ} (H : Submodule (ZMod 2) (PauliIdx n)) (p : PauliIdx n) :
    ∑ h : H, sympSign p h.1 = if p ∈ sympOrth H then (Fintype.card H : ℤ) else 0 := by
  by_cases hp : p ∈ sympOrth H
  · simp only [hp, ↓reduceIte]
    have h1 : ∀ h : H, sympSign p h.1 = 1 := fun h => by simp [sympSign, hp h.1 h.2]
    simp [h1]
  · simp only [hp, ↓reduceIte]
    rw [mem_sympOrth_iff] at hp
    push Not at hp
    obtain ⟨v, hv, hne⟩ := hp
    have hs1 : symp p v = 1 := by
      rcases zmod2_cases (symp p v) with h | h
      · exact absurd h hne
      · exact h
    let vSub : H := ⟨v, hv⟩
    have hshift : ∑ h : H, sympSign p h.1 = ∑ h : H, sympSign p (h + vSub).1 :=
      (Fintype.sum_equiv (Equiv.addRight vSub) _ _ (fun _ => rfl)).symm
    have hneg : ∑ h : H, sympSign p (h + vSub).1 = -(∑ h : H, sympSign p h.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      change sympSign p (h.1 + v) = -sympSign p h.1
      rw [sympSign_add_right]
      simp [sympSign, hs1]
    linarith


/-- Standard computational basis vector `|x₀⟩ : QState n`. -/
def stdBasis {n : ℕ} (x₀ : F2 n) : QState n :=
  fun x => if x = x₀ then 1 else 0

/-- Trace of any Pauli operator `P_p` is `2ⁿ` if `p = 0`, else `0`. -/
lemma trace_pauliApply {n : ℕ} (p : PauliIdx n) :
    ∑ x : F2 n, innerProd (stdBasis x) (pauliApply p (stdBasis x)) =
      if p = 0 then (2 : ℂ) ^ n else 0 := by
  have hdiag : ∀ x : F2 n, innerProd (stdBasis x) (pauliApply p (stdBasis x)) =
      if p.1 = 0 then (chi p.2 x : ℂ) else 0 := by
    intro x
    simp only [innerProd, stdBasis, pauliApply]
    have hterm : ∀ y : F2 n,
        star (if y = x then (1 : ℂ) else 0) * (pauliPh p * (chi p.2 y : ℂ) * (if y + p.1 = x then 1 else 0)) =
        if y = x then (if p.1 = 0 then (chi p.2 x : ℂ) else 0) else 0 := by
      intro y
      by_cases hy : y = x
      · subst hy
        have hiff : y + p.1 = y ↔ p.1 = 0 := by
          constructor
          · intro h; have := congr_arg (y + ·) h; simpa [f2_add_cancel_left, f2_add_self] using this
          · intro h; rw [h, add_zero]
        by_cases hp1 : p.1 = 0
        · simp [hp1, pauliPh, dot_zero_left]
        · have hne : y + p.1 ≠ y := fun hc => hp1 (hiff.mp hc)
          simp [hp1, hne]
      · simp [hy]
    simp_rw [hterm]
    simp
  simp_rw [hdiag]
  by_cases hp1 : p.1 = 0
  · simp only [hp1, ↓reduceIte]
    have hch : (∑ x : F2 n, (chi p.2 x : ℂ)) = ((∑ x : F2 n, chi x p.2 : ℤ) : ℂ) := by
      rw [Int.cast_sum]; refine Finset.sum_congr rfl fun x _ => by rw [chi_comm]
    rw [hch, sum_chi]
    by_cases hp2 : p.2 = 0
    · have hp0 : p = 0 := Prod.ext hp1 hp2
      simp [hp0]
    · have hpne : p ≠ 0 := fun hc => hp2 (congr_arg Prod.snd hc)
      simp [hp2, hpne]
  · have hpne : p ≠ 0 := fun hc => hp1 (congr_arg Prod.fst hc)
    simp [hp1, hpne]


/-- Pauli 4th moment `F_n(ψ) = ∑_{p ∈ 𝔽₂²ⁿ} |⟨ψ | P_p | ψ⟩|⁴` of an `n`-qubit state `ψ`. -/
noncomputable def pauliMoment4 (n : ℕ) (ψ : QState n) : ℝ :=
  ∑ p : PauliIdx n, (Complex.normSq (innerProd ψ (pauliApply p ψ))) ^ 2

end AsymptoticMagic
