module

public import Cantor.InverseSpectral.Realization.InfinitePickLimit
public import Cantor.InverseSpectral.Realization.Boundary.InfiniteMartin
public import Cantor.Operators.RayMartinComparison

/-! # Actual free lower bound and a positive vertical Martin separator

The genuine finite Pick representation gives the free square-root lower
bound, which passes to the actual infinite Martin supremum. Its explicit
formula and continuity turn any positive real gap value into a uniform
positive lower bound on the entire vertical line through that point.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Complex Set

theorem freeMartin_sq (z : ℂ) : freeMartin z ^ 2 = (‖z‖ - z.re) / 2 := by
  rw [freeMartin_eq_rayRoot_re, rayRoot_re]
  simp only [ofReal_zero, zero_sub, norm_neg, add_zero]
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Complex.re_le_norm z)) (by norm_num))

theorem freeMartin_nonneg (z : ℂ) : 0 ≤ freeMartin z := by
  rw [freeMartin_eq_rayRoot_re]
  exact rayRoot_re_nonneg 0 z

theorem freeMartin_pos_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : 0 < freeMartin z := by
  have hs : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hstrict : z.re < ‖z‖ := by
    nlinarith [Complex.re_le_norm z, norm_nonneg z, sq_pos_of_ne_zero hz]
  nlinarith [freeMartin_sq z, freeMartin_nonneg z]

theorem freeMartin_ge_one_of_re_eq {c : ℝ} {z : ℂ} (hz : z.re = c)
    (hn : |c| + 2 ≤ ‖z‖) : 1 ≤ freeMartin z := by
  have hs := freeMartin_sq z
  rw [hz] at hs
  nlinarith [le_abs_self c, freeMartin_nonneg z]

theorem exists_positive_vertical_martin_lower {M : ℂ → ℝ} (hc : Continuous M)
    (hlower : ∀ z, freeMartin z ≤ M z) {c : ℝ} (hpos : 0 < M (c : ℂ)) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, z.re = c → m ≤ M z := by
  let R : ℝ := |c| + 3
  let K : Set ℂ := Metric.closedBall 0 R ∩ {z : ℂ | z.re = c}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_right
    (isClosed_eq Complex.continuous_re continuous_const)
  have hcK : (c : ℂ) ∈ K := by
    constructor
    · simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, R] using (show |c| ≤ |c| + 3 by linarith)
    · simp
  have hpositive : ∀ z ∈ K, 0 < M z := by
    intro z hz
    by_cases him : z.im = 0
    · have heq : z = (c : ℂ) := Complex.ext hz.2 (by simpa using him)
      simpa only [heq] using hpos
    · exact (freeMartin_pos_of_im_ne_zero him).trans_le (hlower z)
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn ⟨(c : ℂ), hcK⟩ hc.continuousOn
  refine ⟨min 1 (M z0), lt_min (by norm_num) (hpositive z0 hz0), ?_⟩
  intro z hz
  by_cases hn : ‖z‖ ≤ R
  · exact (min_le_right _ _).trans (hmin ⟨by simpa only [Metric.mem_closedBall,
      dist_zero_right] using hn, hz⟩)
  · exact (min_le_left _ _).trans ((freeMartin_ge_one_of_re_eq hz (by
      dsimp only [R] at hn
      linarith [lt_of_not_ge hn])).trans (hlower z))

end Cantor.Operators

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary

theorem freeMartin_le_finiteMartin {n : ℕ} (D : FiniteGapData n) (z : ℂ) :
    freeMartin z ≤ D.finiteMartin z := by
  let w := Complex.sqrt (upperFold z)
  have hw0 : 0 ≤ w.im := sqrt_im_nonneg_of_im_nonneg (upperFold_im_nonneg z)
  by_cases hw : 0 < w.im
  · have h := D.finitePickLift_im_ge hw
    rw [D.finitePickLift_of_re_nonneg (sqrt_re_nonneg _)] at h
    have hs : w ^ 2 = upperFold z := Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
    rw [hs] at h
    exact h
  · have hwz : w.im = 0 := le_antisymm (le_of_not_gt hw) hw0
    change w.im ≤ D.finiteMartin z
    rw [hwz]
    exact D.finiteMartin_nonneg z

end Cantor.InverseSpectral.Realization.FiniteGapData

namespace Cantor.InverseSpectral.Realization.Boundary

open Cantor.Operators
open scoped BigOperators

theorem freeMartin_le_infiniteMartin (D : ∀ n, FiniteGapData n) {G : ℝ}
    (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G) (z : ℂ) :
    freeMartin z ≤ infiniteMartin D z :=
  ((D 0).freeMartin_le_finiteMartin z).trans (finiteMartin_le_infiniteMartin D hG 0 z)

end Cantor.InverseSpectral.Realization.Boundary

#print axioms Cantor.Operators.freeMartin_sq
#print axioms Cantor.Operators.freeMartin_nonneg
#print axioms Cantor.Operators.freeMartin_pos_of_im_ne_zero
#print axioms Cantor.Operators.freeMartin_ge_one_of_re_eq
#print axioms Cantor.Operators.exists_positive_vertical_martin_lower
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.freeMartin_le_finiteMartin
#print axioms Cantor.InverseSpectral.Realization.Boundary.freeMartin_le_infiniteMartin
