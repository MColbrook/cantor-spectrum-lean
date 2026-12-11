module

public import Cantor.Operators.RayGreenMajorant
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Kernel-checked uniform quadratic logarithmic remainders

The complex logarithm remainder is reused from pinned Mathlib. Taking
actual real parts gives estimates for log norms, with exact constants.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped Topology

theorem abs_log_norm_one_add_sub_re_le {u : ℂ} (hu : ‖u‖≤1/2) :
    |Real.log ‖1+u‖-u.re|≤‖u‖^2 := by
  have hr := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hu (by norm_num))
  have hi : (1-‖u‖)⁻¹≤2 := by
    apply (inv_le_comm₀ (by linarith : 0<1-‖u‖) (by norm_num : (0:ℝ)<2)).mpr
    linarith
  calc
    _ = |(Complex.log (1+u)-u).re| := by rw [sub_re,Complex.log_re]
    _ ≤ ‖Complex.log (1+u)-u‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖^2*(1-‖u‖)⁻¹/2 := hr
    _ ≤ _ := by nlinarith [sq_nonneg ‖u‖]

theorem abs_log_norm_one_sub_add_re_le {u : ℂ} (hu : ‖u‖≤1/2) :
    |Real.log ‖1-u‖+u.re|≤‖u‖^2 := by
  simpa only [norm_neg,sub_eq_add_neg,Complex.neg_re,sub_neg_eq_add,neg_neg] using
    (abs_log_norm_one_add_sub_re_le (u:=-u) (by simpa only [norm_neg] using hu))

theorem abs_log_norm_ratio_sub_two_re_le {u : ℂ} (hu : ‖u‖≤1/2) :
    |(Real.log ‖1+u‖-Real.log ‖1-u‖)-2*u.re|≤2*‖u‖^2 := by
  have hp := abs_log_norm_one_add_sub_re_le hu
  have hm := abs_log_norm_one_sub_add_re_le hu
  have heq : (Real.log ‖1+u‖-Real.log ‖1-u‖)-2*u.re=
      (Real.log ‖1+u‖-u.re)-(Real.log ‖1-u‖+u.re) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

#print axioms abs_log_norm_one_add_sub_re_le
#print axioms abs_log_norm_one_sub_add_re_le
#print axioms abs_log_norm_ratio_sub_two_re_le

end Cantor.Operators
