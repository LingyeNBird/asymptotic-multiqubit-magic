module

public import AsymptoticMagic.GeneralLowerBound
import Mathlib.Tactic

/-!
# Symplectic Contextuality Definitions & All-`n` Sign-Cube Bridge

Minimal self-contained definitions (`gammaBit`, `gammaSgn`, `pauliPhase_re_eq_gammaSgn`,
`IsSignAssign`, `frustPairs`, `nzPts`, `Qminus`) and the exact all-`n` bridge lemma
`signCubeSum_eq_frustPairs_all`, decoupled from the 4-qubit finite-dimensional search.
-/

@[expose] public section

namespace AsymptoticMagic

open scoped Classical

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  rcases zmod2_cases x with rfl | rfl <;> decide

def gammaBit {n : ℕ} (p q : PauliIdx n) : ZMod 2 :=
  quadForm0 p * quadForm0 q + dot p.1 q.2

/-- Commuting Pauli product sign `(-1)^{γ(p, q)} ∈ {-1, 1}`. -/
def gammaSgn {n : ℕ} (p q : PauliIdx n) : ℤ :=
  if gammaBit p q = 0 then 1 else -1

lemma gammaSgn_eq_pm1 {n : ℕ} (p q : PauliIdx n) : gammaSgn p q = 1 ∨ gammaSgn p q = -1 := by
  unfold gammaSgn; split_ifs <;> simp

lemma gammaSgn_sq {n : ℕ} (p q : PauliIdx n) : gammaSgn p q * gammaSgn p q = 1 := by
  rcases gammaSgn_eq_pm1 p q with h | h <;> rw [h] <;> norm_num

private lemma zmod2_sq (x : ZMod 2) : x * x = x := by
  rcases zmod2_cases x with rfl | rfl <;> decide


private lemma zmod2_two_mul (x : ZMod 2) : 2 * x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_mul_two (x : ZMod 2) : x * 2 = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma sympSign_zero_left' {n : ℕ} (q : PauliIdx n) : sympSign 0 q = 1 := by
  simp [sympSign, symp_zero_left]

/-- Exact agreement between `(pauliPhase p q).re` and `gammaSgn p q` on commuting pairs. -/
lemma pauliPhase_re_eq_gammaSgn {n : ℕ} {p q : PauliIdx n} (hs : symp p q = 0) :
    (pauliPhase p q).re = (gammaSgn p q : ℝ) := by
  have hdot : dot (p + q).1 (p + q).2 = dot p.1 p.2 + dot q.1 q.2 := by
    have h := quadForm0_add p q
    simp only [quadForm0] at h
    rw [h, hs, add_zero]
  have hchi : chi q.2 p.1 = if dot p.1 q.2 = 0 then 1 else -1 := by
    simp only [chi, dot_comm q.2 p.1]
  simp only [pauliPhase, pauliPh, hdot, hchi, gammaSgn, gammaBit, quadForm0]
  rcases zmod2_cases (dot p.1 p.2) with h1 | h1 <;>
  rcases zmod2_cases (dot q.1 q.2) with h2 | h2 <;>
  rcases zmod2_cases (dot p.1 q.2) with h3 | h3 <;>
  simp [h1, h2, h3, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]


/-- A valid `{±1}` sign assignment on `PauliIdx n \ {0}` with `s 0 = 0`. -/
def IsSignAssign {n : ℕ} (s : PauliIdx n → ℤ) : Prop :=
  s 0 = 0 ∧ ∀ p : PauliIdx n, p ≠ 0 → s p = 1 ∨ s p = -1


/-- Number of ordered commuting distinct frustrated pairs `(p, q) ∈ S × S`. -/
def frustPairs {n : ℕ} (S : Finset (PauliIdx n)) (s : PauliIdx n → ℤ) : ℕ :=
  ((S ×ˢ S).filter fun pq =>
    pq.1 ≠ pq.2 ∧ symp pq.1 pq.2 = 0 ∧
    gammaSgn pq.1 pq.2 * s pq.1 * s pq.2 * s (pq.1 + pq.2) = -1).card


/-- Nonzero points of `PauliIdx n`. -/
def nzPts (n : ℕ) : Finset (PauliIdx n) :=
  Finset.univ.erase 0

/-- Elliptic quadric `Q_c⁻ = {p ≠ 0 | Q_c(p) = 0}`. -/
def Qminus {n : ℕ} (c : PauliIdx n) : Finset (PauliIdx n) :=
  (nzPts n).filter fun p => quadForm c p = 0


/-- Existence of an anticommuting partner for any nonzero vector in `PauliIdx m`. -/
private lemma exists_symp_one {m : ℕ} {x : PauliIdx m} (hx : x ≠ 0) :
    ∃ z : PauliIdx m, symp x z = 1 := by
  by_contra hall; push Not at hall
  have hzero : ∀ z : PauliIdx m, symp x z = 0 := fun z =>
    (zmod2_cases (symp x z)).resolve_right (hall z)
  apply hx
  apply Prod.ext <;> ext i
  · have h := hzero (0, fun j => if j = i then 1 else 0)
    simp only [symp, dot_zero_right, dot] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have h := hzero (fun j => if j = i then 1 else 0, 0)
    simp only [symp, dot_zero_right, dot] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm


private lemma card_symp_zero_single {m : ℕ} {x : PauliIdx m} (hx : x ≠ 0) :
    (Finset.univ.filter fun z : PauliIdx m => symp x z = 0).card = 2 ^ (2 * m - 1) := by
  obtain ⟨w, hw⟩ := exists_symp_one hx
  have hdisj : Disjoint (Finset.univ.filter fun z : PauliIdx m => symp x z = 0)
      (Finset.univ.filter fun z : PauliIdx m => symp x z = 1) := by
    rw [Finset.disjoint_left]; intro z h0 h1
    simp only [Finset.mem_filter] at h0 h1; rw [h0.2] at h1; exact absurd h1.2 (by decide)
  have hunion : (Finset.univ.filter fun z : PauliIdx m => symp x z = 0) ∪
      (Finset.univ.filter fun z : PauliIdx m => symp x z = 1) = Finset.univ := by
    ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_cases (symp x z)
  have heq : (Finset.univ.filter fun z : PauliIdx m => symp x z = 0).card =
      (Finset.univ.filter fun z : PauliIdx m => symp x z = 1).card := by
    refine Finset.card_bij (fun z _ => z + w) ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [symp_add_right, hz, hw, zero_add]
    · intro z1 _ z2 _ h; have := congr_arg (· + w) h; simpa [pauliIdx_add_cancel_right] using this
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z + w, ?_, by rw [pauliIdx_add_cancel_right]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [symp_add_right, hz, hw]; decide
  have htot : (Finset.univ : Finset (PauliIdx m)).card = 2 ^ (2 * m) := by
    rw [Finset.card_univ, card_PauliIdx, ← pow_add, ← two_mul]
  have hm1 : 1 ≤ m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; apply hx; apply Prod.ext <;> ext i <;> exact Fin.elim0 i
  have h2m : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    nth_rw 1 [show 2 * m = (2 * m - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, htot, h2m, ← heq] at hcard; omega


/-- Exact bridge from `signCubeSum n σ` to `frustPairs (nzPts n) s` for EVERY `n ≥ 1`. -/
lemma signCubeSum_eq_frustPairs_all {n : ℕ} (hn : 1 ≤ n) {σ : PauliIdx n → ℝ}
    (h0 : σ 0 = 0) (hpm : ∀ p : PauliIdx n, p ≠ 0 → σ p = 1 ∨ σ p = -1) :
    let s : PauliIdx n → ℤ := fun p => if p = 0 then 0 else if σ p = 1 then 1 else -1
    IsSignAssign s ∧
      signCubeSum n σ =
        (((2 ^ (2 * n) - 1) * (2 ^ (2 * n - 1) - 2) : ℕ) : ℝ) / 2 - (frustPairs (nzPts n) s : ℝ) := by
  intro s
  have hs_valid : IsSignAssign s :=
    ⟨by simp [s], fun p hp => by simp only [s, hp, ↓reduceIte]; split_ifs <;> simp⟩
  have hs_cast : ∀ p : PauliIdx n, (s p : ℝ) = σ p := fun p => by
    by_cases hp : p = 0
    · subst hp; simp [s, h0]
    · simp only [s, hp, ↓reduceIte]
      rcases hpm p hp with h | h
      · simp [h]
      · have hne : σ p ≠ 1 := by linarith
        simp only [hne, ↓reduceIte, h]; norm_num
  refine ⟨hs_valid, ?_⟩
  let C := ((nzPts n) ×ˢ (nzPts n)).filter fun pq => pq.1 ≠ pq.2 ∧ symp pq.1 pq.2 = 0
  have hsum_eq : signCubeSum n σ =
      (1 / 2 : ℝ) * ∑ pq ∈ C, ((gammaSgn pq.1 pq.2 * s pq.1 * s pq.2 * s (pq.1 + pq.2) : ℤ) : ℝ) := by
    unfold signCubeSum
    change (∑ q ∈ nzPts n, σ q * ((1 / 2 : ℝ) * ∑ p ∈ (nzPts n).erase q, (pauliPhase q p).re * σ p * σ (q + p))) = _
    have h1 : ∀ q ∈ nzPts n,
        σ q * ((1 / 2 : ℝ) * ∑ p ∈ (nzPts n).erase q, (pauliPhase q p).re * σ p * σ (q + p)) =
        (1 / 2 : ℝ) * ∑ p ∈ nzPts n,
          if q ≠ p ∧ symp q p = 0 then ((gammaSgn q p * s q * s p * s (q + p) : ℤ) : ℝ) else 0 := by
      intro q hqU
      rw [← mul_assoc, mul_comm (σ q), mul_assoc, Finset.mul_sum]
      refine congr_arg ((1 / 2 : ℝ) * ·) ?_
      rw [← Finset.add_sum_erase (nzPts n) _ hqU]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hqp : q ≠ p := Ne.symm (Finset.mem_erase.mp hp).1
      rcases zmod2_cases (symp q p) with hsp | hsp
      · simp only [hqp, hsp, not_false_eq_true, and_self, ↓reduceIte,
          pauliPhase_re_eq_gammaSgn hsp, ← hs_cast]
        push_cast; ring
      · simp only [hqp, hsp, show (1 : ZMod 2) ≠ 0 by decide, and_false, ↓reduceIte,
          (pauliPhase_re_cases q p).2 hsp]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.sum_product']
    exact congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_filter _ _).symm
  have hC_card : C.card = (2 ^ (2 * n) - 1) * (2 ^ (2 * n - 1) - 2) := by
    have hbij : C.card = ∑ q ∈ nzPts n, ((nzPts n).filter fun p => p ≠ q ∧ symp q p = 0).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun pq _ => ⟨pq.1, pq.2⟩) ?_ ?_ ?_
      · rintro ⟨q, p⟩ hqp
        simp only [C, Finset.mem_filter, Finset.mem_product] at hqp
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hqp.1.1, hqp.1.2, hqp.2.1.symm, hqp.2.2⟩
      · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2
      · rintro ⟨q, p⟩ hqp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hqp
        exact ⟨(q, p), by simp [C, hqp.1, hqp.2.1, hqp.2.2.1.symm, hqp.2.2.2], rfl⟩
    rw [hbij]
    have hinner : ∀ q ∈ nzPts n, ((nzPts n).filter fun p => p ≠ q ∧ symp q p = 0).card = 2 ^ (2 * n - 1) - 2 := by
      intro q hq
      have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
      let A0 := Finset.univ.filter fun p : PauliIdx n => symp q p = 0
      have h0A : (0 : PauliIdx n) ∈ A0 := by simp [A0, symp_zero_right]
      have hqA : q ∈ A0 := by simp [A0, symp_self]
      have hsub : ((nzPts n).filter fun p => p ≠ q ∧ symp q p = 0) = (A0.erase 0).erase q := by
        ext p; simp only [A0, nzPts, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]; tauto
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq0, hqA⟩),
          Finset.card_erase_of_mem h0A, card_symp_zero_single hq0]; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hnz : (nzPts n).card = 2 ^ (2 * n) - 1 := by
      rw [nzPts, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_PauliIdx, ← pow_add, ← two_mul]
    rw [hnz]
  have hsum_val : ∑ pq ∈ C, ((gammaSgn pq.1 pq.2 * s pq.1 * s pq.2 * s (pq.1 + pq.2) : ℤ) : ℝ) =
      (C.card : ℝ) - 2 * (frustPairs (nzPts n) s : ℝ) := by
    have hterm : ∀ pq ∈ C,
        ((gammaSgn pq.1 pq.2 * s pq.1 * s pq.2 * s (pq.1 + pq.2) : ℤ) : ℝ) =
        1 - 2 * (if gammaSgn pq.1 pq.2 * s pq.1 * s pq.2 * s (pq.1 + pq.2) = -1 then (1 : ℝ) else 0) := by
      intro pq hpq
      simp only [C, nzPts, Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hpq
      rcases hpq with ⟨⟨hp0, hq0⟩, hne, _⟩
      have hpq0 : pq.1 + pq.2 ≠ 0 := fun h => hne (by
        have := congr_arg (pq.1 + ·) h; simpa [pauliIdx_add_cancel_left] using this.symm)
      rcases gammaSgn_eq_pm1 pq.1 pq.2 with h1 | h1 <;>
      rcases hs_valid.2 pq.1 hp0 with h2 | h2 <;>
      rcases hs_valid.2 pq.2 hq0 with h3 | h3 <;>
      rcases hs_valid.2 (pq.1 + pq.2) hpq0 with h4 | h4 <;>
      simp [h1, h2, h3, h4] <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    refine congr_arg (Nat.cast : ℕ → ℝ) ?_
    unfold frustPairs
    refine congr_arg Finset.card (Finset.ext fun pq => ?_)
    simp only [C, Finset.mem_filter]; tauto
  rw [hsum_eq, hsum_val, hC_card]; ring


end AsymptoticMagic
