module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actual backward preservation of the Riccati upper half-plane

For a genuine solution m'=q-z-m², q real and Im z>0, the integrating-factor
weighted imaginary part has strictly negative derivative. Thus any initial
value in the closed upper half-plane gives strict positivity at every earlier
time. No bounded-potential, recurrence or inverse-spectral assumption is used.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory

def riccatiIntegratingFactor (m : ℝ → ℂ) (x : ℝ) : ℝ :=
  Real.exp (∫ t in (0:ℝ)..x, 2*(m t).re)

def weightedRiccatiIm (m : ℝ → ℂ) (x : ℝ) : ℝ :=
  riccatiIntegratingFactor m x*(m x).im

theorem hasDerivAt_weightedRiccatiIm {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (x : ℝ) :
    HasDerivAt (weightedRiccatiIm m) (-z.im*riccatiIntegratingFactor m x) x := by
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun t => (hm t).continuousAt
  have hc : Continuous (fun t => 2*(m t).re) := continuous_const.mul (Complex.continuous_re.comp hmc)
  have hA := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have him : HasDerivAt (fun t => (m t).im) (((q x:ℂ)-z-(m x)^2).im) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hm x)
  have h := hA.exp.mul him
  convert h using 1
  · rfl
  · simp [riccatiIntegratingFactor,pow_two,Complex.mul_im]
    ring

theorem strictAnti_weightedRiccatiIm {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (hz : 0 < z.im) :
    StrictAnti (weightedRiccatiIm m) := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(hasDerivAt_weightedRiccatiIm hm x).deriv]
  apply mul_neg_of_neg_of_pos (by linarith)
  exact Real.exp_pos _

/-- Genuine nonnegative imaginary part throughout the backward half-line. -/
theorem riccati_im_nonneg_of_nonpos {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (hz : 0 < z.im)
    (hzero : 0 ≤ (m 0).im) {x : ℝ} (hx : x ≤ 0) : 0 ≤ (m x).im := by
  have hinit : 0 ≤ weightedRiccatiIm m 0 := by
    simpa [weightedRiccatiIm,riccatiIntegratingFactor] using hzero
  have hbound := hinit.trans ((strictAnti_weightedRiccatiIm hm hz).antitone hx)
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hbound

/-- Even a real initial value enters the open upper half-plane backwards. -/
theorem riccati_im_pos_of_neg {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (hz : 0 < z.im)
    (hzero : 0 ≤ (m 0).im) {x : ℝ} (hx : x < 0) : 0 < (m x).im := by
  have hinit : 0 ≤ weightedRiccatiIm m 0 := by
    simpa [weightedRiccatiIm,riccatiIntegratingFactor] using hzero
  have hbound := hinit.trans_lt (strictAnti_weightedRiccatiIm hm hz hx)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hbound

/-- The lower half-plane is preserved in the forward direction. -/
theorem riccati_im_nonpos_of_nonneg {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (hz : 0 < z.im)
    (hzero : (m 0).im ≤ 0) {x : ℝ} (hx : 0 ≤ x) : (m x).im ≤ 0 := by
  have hinit : weightedRiccatiIm m 0 ≤ 0 := by
    simpa [weightedRiccatiIm,riccatiIntegratingFactor] using hzero
  have hbound := ((strictAnti_weightedRiccatiIm hm hz).antitone hx).trans hinit
  by_contra hb
  have hpos := mul_pos (Real.exp_pos (∫ t in (0:ℝ)..x, 2*(m t).re)) (lt_of_not_ge hb)
  exact not_lt_of_ge hbound hpos

theorem riccati_im_neg_of_pos {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (hz : 0 < z.im)
    (hzero : (m 0).im ≤ 0) {x : ℝ} (hx : 0 < x) : (m x).im < 0 := by
  have hinit : weightedRiccatiIm m 0 ≤ 0 := by
    simpa [weightedRiccatiIm,riccatiIntegratingFactor] using hzero
  have hbound := (strictAnti_weightedRiccatiIm hm hz hx).trans_le hinit
  by_contra hb
  have hnonneg := mul_nonneg (Real.exp_pos (∫ t in (0:ℝ)..x, 2*(m t).re)).le (le_of_not_gt hb)
  exact not_lt_of_ge hnonneg hbound

end Cantor.Operators

#print axioms Cantor.Operators.hasDerivAt_weightedRiccatiIm
#print axioms Cantor.Operators.strictAnti_weightedRiccatiIm
#print axioms Cantor.Operators.riccati_im_nonneg_of_nonpos
#print axioms Cantor.Operators.riccati_im_pos_of_neg
#print axioms Cantor.Operators.riccati_im_nonpos_of_nonneg
#print axioms Cantor.Operators.riccati_im_neg_of_pos
