module

public import Cantor.InverseSpectral.Realization.UniformReferenceBounds

/-! # Uniform actual Hardy constants from a total-gap budget

The constants are independent of the number and spacing of the finite
positive gaps. No Hardy, coefficient or spectral hypothesis is assumed.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Metric Set TauCeti
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem circleAverage_initialGreenValue_le_two {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Real.circleAverage (fun w =>
      ‖D.initialGreenValue (I*(1+w)/(1-w))‖^(4/3 : ℝ)) 0 r≤2 := by
  have hbase := circleAverage_norm_quadrant_le_center
    (F := fun w => D.initialGreenValue (I*(1+w)/(1-w)))
    D.differentiableOn_initialGreenValue.comp_I_mul_one_add_div_one_sub
    (fun _ hw => D.initialGreenValue_re_pos (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw))
    (fun _ hw => (D.initialGreenValue_im_pos (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)).le)
    hr0 hr1
  have hb : Real.circleAverage (fun w =>
      ‖D.initialGreenValue (I*(1+w)/(1-w))‖^(4/3 : ℝ)) 0 r≤2*‖D.initialGreenValue I‖^(4/3 : ℝ) := by
    simpa using hbase
  have hn : ‖D.initialGreenValue I‖≤(1 : ℝ) :=
    D.initialGreenValue_I_norm_le_half.trans (by norm_num)
  have hp : ‖D.initialGreenValue I‖^(4/3 : ℝ)≤1 := by
    simpa using Real.rpow_le_rpow (norm_nonneg _) hn (by norm_num : (0 : ℝ)≤4/3)
  exact hb.trans (by linarith)

theorem circleAverage_initialWeylValue_le_gap_budget (G : ℝ)
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Real.circleAverage (fun w =>
      ‖D.initialWeylValue (I*(1+w)/(1-w))‖^(4/3 : ℝ)) 0 r≤2*Real.exp (2*G/3) := by
  have hre : ∀w∈ball (0 : ℂ) 1,
      0<(-I*D.initialWeylValue (I*(1+w)/(1-w))).re := by
    intro w hw
    simpa [Complex.mul_re] using
      D.initialWeylValue_im_pos (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)
  have him : ∀w∈ball (0 : ℂ) 1,
      0≤(-I*D.initialWeylValue (I*(1+w)/(1-w))).im := by
    intro w hw
    have h := D.initialWeylValue_re_neg (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)
    simpa [Complex.mul_im] using (neg_nonneg.mpr h.le)
  have hbase := circleAverage_norm_rotated_quadrant_le_center
    (F := fun w => D.initialWeylValue (I*(1+w)/(1-w)))
    D.differentiableOn_initialWeylValue.comp_I_mul_one_add_div_one_sub (-I) (by simp) hre him hr0 hr1
  have hb : Real.circleAverage (fun w =>
      ‖D.initialWeylValue (I*(1+w)/(1-w))‖^(4/3 : ℝ)) 0 r≤2*‖D.initialWeylValue I‖^(4/3 : ℝ) := by
    simpa using hbase
  have hp : ‖D.initialWeylValue I‖^(4/3 : ℝ)≤Real.exp (2*G/3) := by
    calc
      _ ≤ (Real.exp (G/2))^(4/3 : ℝ) := Real.rpow_le_rpow (norm_nonneg _)
        (D.initialWeylValue_I_norm_bounds G hG).2 (by norm_num)
      _ = Real.exp (2*G/3) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
        congr 1
        ring
  exact hb.trans (mul_le_mul_of_nonneg_left hp (by norm_num))

#print axioms circleAverage_initialGreenValue_le_two
#print axioms circleAverage_initialWeylValue_le_gap_budget

end Cantor.InverseSpectral.Realization.FiniteGapData
