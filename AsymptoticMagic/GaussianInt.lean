module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Gaussian Integer Embedding (`ℤ[i] →+* ℂ`)
-/

@[expose] public section

namespace AsymptoticMagic

abbrev GI := GaussianInt

/-- Ring homomorphism embedding `GaussianInt` into `ℂ`. -/
def giToComplex : GI →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' a b := by
    cases a; cases b
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring_nf
    rw [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' a b := by
    cases a; cases b
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
    ring

@[simp] lemma giToComplex_mk (a b : ℤ) :
    giToComplex ⟨a, b⟩ = (a : ℂ) + (b : ℂ) * Complex.I := rfl

end AsymptoticMagic
