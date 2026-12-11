module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Exact Cauchy-kernel interval integrals

These are actual complex Bochner integrals over real intervals, evaluated by
Mathlib's Banach-valued fundamental theorem of calculus. They support the
finite-gap phase/product identification in the inverse construction.
-/

@[expose] public section

namespace Cantor.InverseSpectral

open Complex MeasureTheory Set

theorem real_sub_complex_ne_zero {z : ℂ} (hz : z.im≠0) (t : ℝ) :
    (t:ℂ)-z≠0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub,neg_eq_zero] at hi
  exact hz hi

theorem continuous_inverse_real_sub_complex {z : ℂ} (hz : z.im≠0) :
    Continuous (fun t : ℝ => ((t:ℂ)-z)⁻¹) :=
  (Complex.continuous_ofReal.sub continuous_const).inv₀ (real_sub_complex_ne_zero hz)

theorem hasDerivAt_neg_inverse_real_sub_complex {z : ℂ} (hz : z.im≠0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -((s:ℂ)-z)⁻¹) ((((t:ℂ)-z)⁻¹)^2) t := by
  have hbase : HasDerivAt (fun s : ℝ => (s:ℂ)-z) 1 t :=
    by simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
      Complex.ofRealCLM.hasDerivAt.sub_const z
  simpa only [neg_div,one_div,neg_neg,inv_pow] using!
    (hbase.inv (real_sub_complex_ne_zero hz t)).neg

theorem intervalIntegrable_inverse_real_sub_complex_sq {z : ℂ} (hz : z.im≠0) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (((t:ℂ)-z)⁻¹)^2) volume a b :=
  ((continuous_inverse_real_sub_complex hz).pow 2).intervalIntegrable a b

theorem integral_inverse_real_sub_complex_sq {z : ℂ} (hz : z.im≠0) (a b : ℝ) :
    (∫ t in a..b, (((t:ℂ)-z)⁻¹)^2) = ((a:ℂ)-z)⁻¹-((b:ℂ)-z)⁻¹ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_neg_inverse_real_sub_complex hz t)
    (intervalIntegrable_inverse_real_sub_complex_sq hz a b)
  simpa only [neg_sub_neg] using h

theorem setIntegral_inverse_real_sub_complex_sq {z : ℂ} (hz : z.im≠0)
    {a b : ℝ} (hab : a≤b) :
    (∫ t in Ioo a b, (((t:ℂ)-z)⁻¹)^2) = ((a:ℂ)-z)⁻¹-((b:ℂ)-z)⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab]
  exact integral_inverse_real_sub_complex_sq hz a b

#print axioms real_sub_complex_ne_zero
#print axioms continuous_inverse_real_sub_complex
#print axioms hasDerivAt_neg_inverse_real_sub_complex
#print axioms intervalIntegrable_inverse_real_sub_complex_sq
#print axioms integral_inverse_real_sub_complex_sq
#print axioms setIntegral_inverse_real_sub_complex_sq

end Cantor.InverseSpectral
