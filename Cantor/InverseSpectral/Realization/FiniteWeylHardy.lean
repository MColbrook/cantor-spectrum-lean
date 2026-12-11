module

public import Cantor.InverseSpectral.Realization.FiniteGreenDiagonal
public import Cantor.InverseSpectral.Realization.QuadrantHardy

/-! # Actual finite-gap Weyl references have genuine radial Hardy bounds

The initial rational function and its logarithmic square root are the
constructed functions, not analytic or Pick data supplied as assumptions.
Their actual Green value and Weyl value lie in the required quadrants.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Metric Set TauCeti
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem differentiableOn_initialRational :
    DifferentiableOn ℂ D.initialRational UpperHalfPlane.upperHalfPlaneSet := by
  have hQ : DifferentiableOn ℂ
      (fun z => D.lowerEndpointInterlacing.nodePolynomial.eval z/
        D.lowerEndpointInterlacing.zeroPolynomial.eval z) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have hden : D.lowerEndpointInterlacing.zeroPolynomial.eval z≠0 := by
      rw [D.initial_zeroPolynomial_eval]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => complex_sub_ofReal_ne_zero hz.ne' _)
    exact ((D.lowerEndpointInterlacing.nodePolynomial.hasDerivAt z).differentiableAt.div
      (D.lowerEndpointInterlacing.zeroPolynomial.hasDerivAt z).differentiableAt hden).differentiableWithinAt
  exact hQ.congr (fun z hz => D.initialRational_eq_interlacing hz.ne')

theorem differentiableOn_initialWeylValue :
    DifferentiableOn ℂ D.initialWeylValue UpperHalfPlane.upperHalfPlaneSet := by
  have hlog := D.differentiableOn_initialRational.clog (fun z hz =>
    Complex.mem_slitPlane_iff.mpr (Or.inr (D.initialRational_im_pos hz).ne'))
  exact ((hlog.div_const 2).cexp).const_mul I

def initialGreenValue (z : ℂ) : ℂ := -1/(2*D.initialWeylValue z)

theorem initialGreenValue_eq_diagonal {z : ℂ} (hz : 0<z.im) :
    D.initialGreenValue z=D.finiteGreenDiagonal z 0 :=
  (D.finiteGreenDiagonal_zero hz).symm

theorem differentiableOn_initialGreenValue :
    DifferentiableOn ℂ D.initialGreenValue UpperHalfPlane.upperHalfPlaneSet :=
  (differentiableOn_const (-1 : ℂ)).div (D.differentiableOn_initialWeylValue.const_mul 2)
    (fun z hz => mul_ne_zero (by norm_num) (D.initialWeylValue_ne_zero hz))

theorem initialGreenValue_re_pos {z : ℂ} (hz : 0<z.im) : 0<(D.initialGreenValue z).re := by
  have hnorm : 0<Complex.normSq (2*D.initialWeylValue z) :=
    Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) (D.initialWeylValue_ne_zero hz))
  rw [initialGreenValue,neg_div,one_div,Complex.neg_re,Complex.inv_re,← neg_div]
  apply div_pos _ hnorm
  have he : (2*D.initialWeylValue z).re=2*(D.initialWeylValue z).re := by
    norm_num [Complex.mul_re]
  rw [he]
  linarith [D.initialWeylValue_re_neg hz]

theorem initialGreenValue_im_pos {z : ℂ} (hz : 0<z.im) : 0<(D.initialGreenValue z).im := by
  have hnorm : 0<Complex.normSq (2*D.initialWeylValue z) :=
    Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) (D.initialWeylValue_ne_zero hz))
  rw [initialGreenValue,neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  apply div_pos _ hnorm
  have he : (2*D.initialWeylValue z).im=2*(D.initialWeylValue z).im := by
    norm_num [Complex.mul_im]
  rw [he]
  exact mul_pos (by norm_num) (D.initialWeylValue_im_pos hz)

theorem circleAverage_initialGreenValue_bound :
    ∃C : ℝ, 0≤C ∧ ∀r : ℝ, 0≤r → r<1 →
      Real.circleAverage (fun w =>
        ‖D.initialGreenValue (I*(1+w)/(1-w))‖^(4/3 : ℝ)) 0 r≤C :=
  exists_circleAverage_norm_quadrant_bound
    D.differentiableOn_initialGreenValue.comp_I_mul_one_add_div_one_sub
    (fun _ hw => D.initialGreenValue_re_pos (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw))
    (fun _ hw => (D.initialGreenValue_im_pos (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)).le)

theorem circleAverage_initialWeylValue_bound :
    ∃C : ℝ, 0≤C ∧ ∀r : ℝ, 0≤r → r<1 →
      Real.circleAverage (fun w =>
        ‖D.initialWeylValue (I*(1+w)/(1-w))‖^(4/3 : ℝ)) 0 r≤C := by
  apply exists_circleAverage_norm_rotated_quadrant_bound
    D.differentiableOn_initialWeylValue.comp_I_mul_one_add_div_one_sub (-I) (by simp)
  · intro w hw
    simpa [Complex.mul_re] using
      D.initialWeylValue_im_pos (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)
  · intro w hw
    have h := D.initialWeylValue_re_neg (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)
    simpa [Complex.mul_im] using (neg_nonneg.mpr h.le)

#print axioms differentiableOn_initialRational
#print axioms differentiableOn_initialWeylValue
#print axioms initialGreenValue_eq_diagonal
#print axioms differentiableOn_initialGreenValue
#print axioms initialGreenValue_re_pos
#print axioms initialGreenValue_im_pos
#print axioms circleAverage_initialGreenValue_bound
#print axioms circleAverage_initialWeylValue_bound

end Cantor.InverseSpectral.Realization.FiniteGapData
