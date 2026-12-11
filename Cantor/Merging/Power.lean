module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Exact power cost of interval merging

The convex four-point argument here proves the real-power inequality used in
Lemma 3.2 of Matthew J. Colbrook's supplied manuscript. The exponent is exactly
`log (τ+2) / log 2`; it is not rounded to an integer.

The convexity and secant lemmas reuse Mathlib's `convexOn_rpow` and
`ConvexOn.secant_mono_aux1`, at the project-pinned Mathlib revision. Attribution
to the mathematical source and Mathlib is recorded in the project audit.
-/

public section

noncomputable section

namespace Cantor.Merging

open Set

/-- The real exponent in the manuscript's merging bound. -/
@[expose] def exponent (τ : ℝ) : ℝ := Real.log (τ+2) / Real.log 2

theorem exponent_ge_one {τ : ℝ} (hτ : 1 ≤ τ) : 1 ≤ exponent τ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hlog).mpr
  simpa using Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ τ+2)

theorem two_rpow_exponent {τ : ℝ} (hτ : 1 ≤ τ) :
    (2 : ℝ) ^ exponent τ = τ+2 := by
  exact Real.rpow_logb (by norm_num) (by norm_num) (by linarith)

/-- The four-point convexity inequality governing the cost of a binary merge. -/
theorem power_merge_le {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 < b) (hab : b ≤ a) :
    a^p + ((2:ℝ)^p-1)*b^p ≤ (a+b)^p := by
  have ha : 0 < a := hb.trans_le hab
  have hm : (2*b)^p = (2:ℝ)^p*b^p := Real.mul_rpow (by norm_num) hb.le
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst a
    rw [show b+b = 2*b by ring, hm]
    nlinarith
  · have hconv := convexOn_rpow hp
    have h₁ := hconv.secant_mono_aux1 (x := b) (y := a) (z := a+b)
      hb.le (by linarith : 0 ≤ a+b) hlt (by linarith : a < a+b)
    have h₂ := hconv.secant_mono_aux1 (x := b) (y := 2*b) (z := a+b)
      hb.le (by linarith : 0 ≤ a+b) (by linarith : b < 2*b)
      (by linarith : 2*b < a+b)
    rw [hm] at h₂
    nlinarith

theorem exponent_merge_le {τ a b : ℝ} (hτ : 1 ≤ τ) (hb : 0 < b) (hab : b ≤ a) :
    a ^ exponent τ + (τ+1)*b ^ exponent τ ≤ (a+b) ^ exponent τ := by
  have h := power_merge_le (exponent_ge_one hτ) hb hab
  rw [two_rpow_exponent hτ] at h
  have heq : τ+2-1 = τ+1 := by ring
  rwa [heq] at h

/-- Nonnegative real powers with exponent at least one are superadditive. -/
theorem power_add_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^p + b^p ≤ (a+b)^p := by
  by_cases ha0 : a = 0
  · subst a
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  by_cases hb0 : b = 0
  · subst b
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hconv := convexOn_rpow hp
  have h₁ := hconv.secant_mono_aux1 (x := 0) (y := a) (z := a+b)
    (by norm_num : (0:ℝ) ∈ Ici 0) (by linarith : 0 ≤ a+b) hap
    (by linarith : a < a+b)
  have h₂ := hconv.secant_mono_aux1 (x := 0) (y := b) (z := a+b)
    (by norm_num : (0:ℝ) ∈ Ici 0) (by linarith : 0 ≤ a+b) hbp
    (by linarith : b < a+b)
  simp only [sub_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, zero_add] at h₁ h₂
  nlinarith

theorem sum_power_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i)^p ≤ (∑ i ∈ s, f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | @insert i s hi ih =>
    have his : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl (ih his)).trans
      (power_add_le (a := f i) (b := ∑ j ∈ s, f j) hp
        (hf i (Finset.mem_insert_self _ _)) (Finset.sum_nonneg his))

#print axioms exponent_ge_one
#print axioms two_rpow_exponent
#print axioms power_merge_le
#print axioms exponent_merge_le
#print axioms power_add_le
#print axioms sum_power_le

end Cantor.Merging
