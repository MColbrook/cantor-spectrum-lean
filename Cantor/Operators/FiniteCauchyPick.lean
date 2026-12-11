module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Strict Pick positivity of an inverse finite Cauchy transform

Positive real weights at real nodes make their genuine finite Cauchy sum
strictly lower half-plane valued above the real axis. Its actual reciprocal
therefore has strictly positive imaginary part. No mass normalization,
interlacing, rational identity or inverse-spectral existence is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open scoped BigOperators

def finiteCauchyTransform {ι : Type*} [Fintype ι] (c w : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i : ι, (w i:ℂ)/(z-(c i:ℂ))

theorem im_cauchyTerm_neg {c w : ℝ} {z : ℂ} (hw : 0 < w) (hz : 0 < z.im) :
    ((w:ℂ)/(z-(c:ℂ))).im < 0 := by
  have hne : z-(c:ℂ) ≠ 0 := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at him
    linarith
  have hden : 0 < Complex.normSq (z-(c:ℂ)) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hne) 2
  have hnum : -w*z.im < 0 := by nlinarith [mul_pos hw hz]
  have heq : ((w:ℂ)/(z-(c:ℂ))).im = (-w*z.im)/Complex.normSq (z-(c:ℂ)) := by
    simp [Complex.div_im]
    ring
  rw [heq]
  exact div_neg_of_neg_of_pos hnum hden

theorem finiteCauchyTransform_im_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    (c w : ι → ℝ) (hw : ∀ i, 0 < w i) {z : ℂ} (hz : 0 < z.im) :
    (finiteCauchyTransform c w z).im < 0 := by
  have heq : (finiteCauchyTransform c w z).im =
      ∑ i : ι, ((w i:ℂ)/(z-(c i:ℂ))).im := by
    change Complex.imCLM (∑ i : ι, (w i:ℂ)/(z-(c i:ℂ))) = _
    rw [map_sum]
    rfl
  rw [heq]
  exact Finset.sum_neg (fun i _ => im_cauchyTerm_neg (hw i) hz) Finset.univ_nonempty

theorem finiteCauchyTransform_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (c w : ι → ℝ) (hw : ∀ i, 0 < w i) {z : ℂ} (hz : 0 < z.im) :
    finiteCauchyTransform c w z ≠ 0 := by
  intro heq
  have him := finiteCauchyTransform_im_neg c w hw hz
  rw [heq] at him
  exact lt_irrefl 0 him

/-- The actual reciprocal Cauchy transform is strictly Pick, without any
weight-sum normalization. -/
theorem finiteCauchyTransform_inv_im_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (c w : ι → ℝ) (hw : ∀ i, 0 < w i) {z : ℂ} (hz : 0 < z.im) :
    0 < ((finiteCauchyTransform c w z)⁻¹).im := by
  have hden : 0 < Complex.normSq (finiteCauchyTransform c w z) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (finiteCauchyTransform_ne_zero c w hw hz)) 2
  rw [Complex.inv_im]
  exact div_pos (neg_pos.mpr (finiteCauchyTransform_im_neg c w hw hz)) hden

end Cantor.Operators

#print axioms Cantor.Operators.im_cauchyTerm_neg
#print axioms Cantor.Operators.finiteCauchyTransform_im_neg
#print axioms Cantor.Operators.finiteCauchyTransform_ne_zero
#print axioms Cantor.Operators.finiteCauchyTransform_inv_im_pos
