module

public import Cantor.InverseSpectral.Realization.FiniteResolvent

/-! # Exact moving-divisor formula for the constructed Weyl Green diagonal

The actual Schrödinger Wronskian is constant. Its explicit Riccati
coefficients identify the product of the actual normalized L² solutions,
and hence the diagonal of their genuine Green kernel, with the divisor
polynomial formula. The canonical resolvent identification is imported.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem initialWeylValue_ne_zero {z : ℂ} (hz : 0<z.im) : D.initialWeylValue z≠0 := by
  intro h
  have hi := D.initialWeylValue_im_pos hz
  simpa [h] using hi

theorem initialDiscriminant_ne_zero {z : ℂ} (hz : 0<z.im) : D.initialDiscriminant z≠0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (D.greenNumerator_ne_zero hz.ne' 0))
    (D.initialWeylValue_ne_zero hz)

theorem right_sub_left_weylCoefficient {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    D.rightWeylCoefficient z x-D.leftWeylCoefficient z x =
      D.initialDiscriminant z/D.greenNumerator z x := by
  unfold rightWeylCoefficient leftWeylCoefficient weylCoefficient
  field_simp [D.greenNumerator_ne_zero hz x] <;> ring

theorem finiteWeylSolution_product {z : ℂ} (hz : 0<z.im) (x : ℝ) :
    D.leftWeylSolution z x*D.rightWeylSolution z x =
      D.greenNumerator z x/D.greenNumerator z 0 := by
  have hW := Cantor.Operators.weylWronskian_constant
    (D.hasDerivAt_leftWeylSolution hz.ne') (D.hasDerivAt_leftWeylDerivative hz.ne')
    (D.hasDerivAt_rightWeylSolution hz.ne') (D.hasDerivAt_rightWeylDerivative hz.ne') x
  rw [D.finiteWeylWronskian hz.ne'] at hW
  change D.leftWeylSolution z x*(D.rightWeylCoefficient z x*D.rightWeylSolution z x)-
    (D.leftWeylCoefficient z x*D.leftWeylSolution z x)*D.rightWeylSolution z x =
      2*D.initialWeylValue z at hW
  have hprod : (D.rightWeylCoefficient z x-D.leftWeylCoefficient z x)*
      (D.leftWeylSolution z x*D.rightWeylSolution z x)=2*D.initialWeylValue z := by
    linear_combination hW
  rw [D.right_sub_left_weylCoefficient hz.ne',initialDiscriminant] at hprod
  field_simp [D.greenNumerator_ne_zero hz.ne' x] at hprod
  have heq : (2*D.initialWeylValue z)*
      (D.greenNumerator z 0*(D.leftWeylSolution z x*D.rightWeylSolution z x)) =
      (2*D.initialWeylValue z)*D.greenNumerator z x := by
    linear_combination 2*hprod
  have hc := mul_left_cancel₀ (mul_ne_zero (by norm_num) (D.initialWeylValue_ne_zero hz)) heq
  apply (eq_div_iff (D.greenNumerator_ne_zero hz.ne' 0)).mpr
  linear_combination hc

def finiteGreenDiagonal (z : ℂ) (x : ℝ) : ℂ :=
  -(D.leftWeylSolution z x*D.rightWeylSolution z x)/
    Cantor.Operators.weylWronskian (D.leftWeylSolution z) (D.leftWeylDerivative z)
      (D.rightWeylSolution z) (D.rightWeylDerivative z)

theorem finiteGreenDiagonal_eq {z : ℂ} (hz : 0<z.im) (x : ℝ) :
    D.finiteGreenDiagonal z x = -D.greenNumerator z x/D.initialDiscriminant z := by
  rw [finiteGreenDiagonal,D.finiteWeylSolution_product hz,D.finiteWeylWronskian hz.ne']
  unfold initialDiscriminant
  field_simp [D.greenNumerator_ne_zero hz.ne' 0,D.initialWeylValue_ne_zero hz]

theorem finiteGreenDiagonal_zero {z : ℂ} (hz : 0<z.im) :
    D.finiteGreenDiagonal z 0 = -1/(2*D.initialWeylValue z) := by
  rw [finiteGreenDiagonal,D.leftWeylSolution_zero,D.rightWeylSolution_zero,
    D.finiteWeylWronskian hz.ne']
  simp

theorem finiteGreenDiagonal_eq_neg_inv {z : ℂ} (hz : 0<z.im) (x : ℝ) :
    D.finiteGreenDiagonal z x = -(D.rightWeylCoefficient z x-D.leftWeylCoefficient z x)⁻¹ := by
  rw [D.finiteGreenDiagonal_eq hz,D.right_sub_left_weylCoefficient hz.ne']
  field_simp [D.greenNumerator_ne_zero hz.ne' x,D.initialDiscriminant_ne_zero hz]

theorem finiteGreenDiagonal_im_nonneg {z : ℂ} (hz : 0<z.im) (x : ℝ) :
    0≤(D.finiteGreenDiagonal z x).im := by
  rw [D.finiteGreenDiagonal_eq_neg_inv hz,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  rw [Complex.sub_im]
  exact sub_nonneg.mpr ((D.leftWeylCoefficient_im_nonpos hz x).trans
    (D.rightWeylCoefficient_im_nonneg hz x))

theorem initialWeylValue_re_neg {z : ℂ} (hz : 0<z.im) : (D.initialWeylValue z).re<0 := by
  have hs : (D.initialWeylValue z)^2 = -D.initialRational z :=
    positiveWeylRoot_sq (D.initialRational_ne_zero hz.ne')
  have hi := congrArg Complex.im hs
  simp only [pow_two,Complex.mul_im,Complex.neg_im] at hi
  by_contra hneg
  have hnonneg : 0≤(D.initialWeylValue z).re := le_of_not_gt hneg
  have hm := mul_nonneg hnonneg (D.initialWeylValue_im_pos hz).le
  linarith [D.initialRational_im_pos hz]

#print axioms initialWeylValue_ne_zero
#print axioms initialDiscriminant_ne_zero
#print axioms right_sub_left_weylCoefficient
#print axioms finiteWeylSolution_product
#print axioms finiteGreenDiagonal_eq
#print axioms finiteGreenDiagonal_zero
#print axioms finiteGreenDiagonal_eq_neg_inv
#print axioms finiteGreenDiagonal_im_nonneg
#print axioms initialWeylValue_re_neg

end Cantor.InverseSpectral.Realization.FiniteGapData
