module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # The literal imaginary Cauchy transform is pi times the actual Poisson integral

The convention is the genuine resolvent integral integral (t-z)^(-1),
so the imaginary part is positive in the upper half-plane. The density
form is proved from the actual withDensity identity. Only L1 density
and almost-everywhere nonnegativity are required; there is no L2 or
reflectionless input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology

theorem im_resolventTransform_eq_pi_poisson (nu : Measure ℝ) [IsFiniteMeasure nu] (z : ℂ) :
    (resolventTransform nu z).im=Real.pi*upperHalfPlanePoissonIntegral nu z := by
  rw [im_resolventTransform,upperHalfPlanePoissonIntegral_def,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by
    change z.im/((t-z.re)^2+z.im^2)=Real.pi*upperHalfPlanePoissonKernel z t
    have hnorm : normSq ((t:ℂ)-z)=(t-z.re)^2+z.im^2 := by
      simp only [normSq_apply,sub_re,ofReal_re,sub_im,ofReal_im,zero_sub]
      ring
    rw [upperHalfPlanePoissonKernel_eq,hnorm]
    calc
      z.im/((t-z.re)^2+z.im^2)=
          (Real.pi*Real.pi⁻¹)*(z.im/((t-z.re)^2+z.im^2)) := by
        rw [mul_inv_cancel₀ Real.pi_ne_zero,one_mul]
      _=Real.pi*(z.im/(Real.pi*((t-z.re)^2+z.im^2))) := by
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring)

theorem poisson_integral_eq_real_function_of_density
    {nu : Measure ℝ} {w : ℝ→ℝ} (hw : Integrable w volume)
    (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu) (z : ℂ) :
    upperHalfPlanePoissonIntegral nu z=
      (upperHalfPlanePoissonIntegralFun (fun t => (w t:ℂ)) z).re := by
  have hwPi : Integrable (fun t => (w t:ℂ)) upperHalfPlanePoissonMeasure :=
    integrable_upperHalfPlanePoissonMeasure_of_integrable hw.ofReal
  rw [re_upperHalfPlanePoissonIntegralFun hwPi,←hrepr,upperHalfPlanePoissonIntegral_def]
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hw.aestronglyMeasurable.aemeasurable hw0]
  simp only [smul_eq_mul,ofReal_re]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => mul_comm _ _)

theorem im_resolventTransform_eq_pi_poisson_function
    {nu : Measure ℝ} [IsFiniteMeasure nu] {w : ℝ→ℝ} (hw : Integrable w volume)
    (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu) (z : ℂ) :
    (resolventTransform nu z).im=
      Real.pi*(upperHalfPlanePoissonIntegralFun (fun t => (w t:ℂ)) z).re := by
  rw [im_resolventTransform_eq_pi_poisson,poisson_integral_eq_real_function_of_density hw hw0 hrepr]

#print axioms im_resolventTransform_eq_pi_poisson
#print axioms poisson_integral_eq_real_function_of_density
#print axioms im_resolventTransform_eq_pi_poisson_function

end Cantor.InverseSpectral.DirectCauchy
