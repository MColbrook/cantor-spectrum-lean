module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.CauchyTranslate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Exact Poisson density and uniformly bounded mass of actual translates

The normalization at i is the actual kernel 1/(pi*(1+t^2)). The Poisson
measure is dt/(1+t^2). The normalization calculation adapts the canonical
Tau Ceti proof of integrable_upperHalfPlanePoissonMeasure_iff, with
attribution to its contributors at the pinned revision.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology ENNReal

def cauchyTranslateBoundary (nu : Measure ℝ) (epsilon : ℝ) (t : ℝ) : ℝ :=
  cauchyRootTranslate nu epsilon (t:ℂ)

theorem poisson_density_at_I_eq_weighted_mass {f : ℝ→ℝ}
    (hf : AEStronglyMeasurable f volume) :
    upperHalfPlanePoissonLIntegral (volume.withDensity (fun t => ‖f t‖ₑ)) I=
      ENNReal.ofReal Real.pi⁻¹*(∫⁻t,‖f t‖ₑ∂upperHalfPlanePoissonMeasure) := by
  have hd : Measurable (fun t : ℝ => ENNReal.ofReal (1+t^2)⁻¹) := by fun_prop
  rw [upperHalfPlanePoissonLIntegral_def,upperHalfPlanePoissonMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul₀ hf.eNorm (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable hf.eNorm,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply,upperHalfPlanePoissonKernel_I,mul_inv]
  rw [ENNReal.ofReal_mul (by positivity)]
  ring

theorem actual_cauchy_translate_boundary_integrable (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hnu : nu≠0) {epsilon : ℝ} (he : 0<epsilon) :
    Continuous (cauchyTranslateBoundary nu epsilon) ∧
      (∀t,0≤cauchyTranslateBoundary nu epsilon t) ∧
      Integrable (cauchyTranslateBoundary nu epsilon) upperHalfPlanePoissonMeasure := by
  obtain ⟨hc,hh,h0,hb,hrep⟩ := actual_cauchy_root_translate_data nu hnu he
  have hfc : Continuous (cauchyTranslateBoundary nu epsilon) :=
    hc.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  have hf0 (t : ℝ) : 0≤cauchyTranslateBoundary nu epsilon t := h0 _ (by simp)
  refine ⟨hfc,hf0,?_⟩
  apply (integrable_const (μ:=upperHalfPlanePoissonMeasure)
    (2*Real.sqrt (nu.real univ/epsilon))).mono' hfc.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (hf0 t)]
  exact hb _ (by simp)

theorem actual_cauchy_translate_extended_poisson (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hnu : nu≠0) {epsilon : ℝ} (he : 0<epsilon) {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    ENNReal.ofReal (cauchyRootTranslate nu epsilon z)=
      upperHalfPlanePoissonLIntegral
        (volume.withDensity (fun t => ‖cauchyTranslateBoundary nu epsilon t‖ₑ)) z := by
  obtain ⟨hc,hh,h0,hb,hrep⟩ := actual_cauchy_root_translate_data nu hnu he
  obtain ⟨hfc,hf0,hfi⟩ := actual_cauchy_translate_boundary_integrable nu hnu he
  have heq : (fun t => ‖cauchyTranslateBoundary nu epsilon t‖ₑ)=
      (fun t => ENNReal.ofReal (cauchyTranslateBoundary nu epsilon t)) :=
    funext (fun t => Real.eNorm_of_nonneg (hf0 t))
  have hreal : cauchyRootTranslate nu epsilon z=
      upperHalfPlanePoissonIntegral
        (volume.withDensity (fun t => ‖cauchyTranslateBoundary nu epsilon t‖ₑ)) z := by
    rw [hrep z hz,upperHalfPlanePoissonIntegral_def,heq,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hfc.measurable.aemeasurable
        (Eventually.of_forall hf0)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => mul_comm _ _)
  rw [hreal,ofReal_upperHalfPlanePoissonIntegral (isPoissonFinite_withDensity_enorm hfi)]

theorem actual_cauchy_translate_weighted_mass_le (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hnu : nu≠0) {epsilon : ℝ} (he : 0<epsilon) :
    (∫⁻t,‖cauchyTranslateBoundary nu epsilon t‖ₑ∂upperHalfPlanePoissonMeasure)≤
      ENNReal.ofReal (2*Real.pi*Real.sqrt (nu.real univ)) := by
  obtain ⟨hfc,hf0,hfi⟩ := actual_cauchy_translate_boundary_integrable nu hnu he
  have hP := poisson_density_at_I_eq_weighted_mass hfc.aestronglyMeasurable
  have hrep := actual_cauchy_translate_extended_poisson nu hnu he (z:=I) (by simp)
  have hheight : (1:ℝ)≤(I+(epsilon:ℂ)*I).im := by simp;linarith
  have hpoint : cauchyRootTranslate nu epsilon I≤2*Real.sqrt (nu.real univ) := by
    simpa only [cauchyRootTranslate,div_one] using
      cauchyRootMajorant_le_of_height nu zero_lt_one hheight
  calc
    _=ENNReal.ofReal Real.pi*(ENNReal.ofReal Real.pi⁻¹*
        (∫⁻t,‖cauchyTranslateBoundary nu epsilon t‖ₑ∂upperHalfPlanePoissonMeasure)) := by
      rw [←mul_assoc,←ENNReal.ofReal_mul Real.pi_pos.le,mul_inv_cancel₀ Real.pi_ne_zero,
        ENNReal.ofReal_one,one_mul]
    _=ENNReal.ofReal Real.pi*ENNReal.ofReal (cauchyRootTranslate nu epsilon I) := by
      rw [←hP,←hrep]
    _≤ENNReal.ofReal Real.pi*ENNReal.ofReal (2*Real.sqrt (nu.real univ)) := by
      gcongr <;> exact hpoint
    _=ENNReal.ofReal (2*Real.pi*Real.sqrt (nu.real univ)) := by
      rw [←ENNReal.ofReal_mul Real.pi_pos.le]
      congr 1
      ring

#print axioms poisson_density_at_I_eq_weighted_mass
#print axioms actual_cauchy_translate_boundary_integrable
#print axioms actual_cauchy_translate_extended_poisson
#print axioms actual_cauchy_translate_weighted_mass_le

end Cantor.InverseSpectral.DirectCauchy
