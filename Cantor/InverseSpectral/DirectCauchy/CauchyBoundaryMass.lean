module

public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.NontangentialImaginary
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.VerticalTrace
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Measure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Actual boundary mass of a finite positive Cauchy transform

Canonical measure Fatou identifies any genuine vertical imaginary trace
with the Radon--Nikodym density, even when the measure has a singular
part. The canonical Lebesgue decomposition then proves integrability
and a mass bound. No absolute continuity of a weak limit is inferred.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology ENNReal

theorem ae_im_resolventTransform_vertical_rnDeriv (nu : Measure ℝ) [IsFiniteMeasure nu] :
    ∀ᵐx : ℝ,Tendsto (fun y : ℝ => (resolventTransform nu ((x:ℂ)+(y:ℂ)*I)).im)
      (𝓝[>] 0) (𝓝 (Real.pi*(nu.rnDeriv volume x).toReal)) := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral
    (isPoissonFinite_of_isFiniteMeasure nu)] with x hx
  have hcone := (hx (1+1)).mono_left (upperCone_filter_le_canonical x 1)
  have ht := (hcone.comp (upper_vertical_tendsto_cone x zero_lt_one)).const_mul Real.pi
  simpa only [Function.comp_def,im_resolventTransform_eq_pi_poisson] using ht

theorem integrable_boundary_density_and_mass_bound_of_cauchy_trace
    {nu : Measure ℝ} [IsFiniteMeasure nu] {K : Set ℝ} {g : ℝ→ℝ}
    (htrace : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => (resolventTransform nu ((x:ℂ)+(y:ℂ)*I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi*g x))) :
    (g=ᵐ[volume.restrict K] fun x => (nu.rnDeriv volume x).toReal) ∧
      (∀ᵐ(x : ℝ) ∂volume.restrict K,0≤g x) ∧ IntegrableOn g K ∧
      (∫x in K,g x)≤nu.real K ∧ (∫x in K,g x)≤nu.real univ := by
  have heq : g=ᵐ[volume.restrict K] fun x => (nu.rnDeriv volume x).toReal := by
    filter_upwards [htrace,ae_restrict_of_ae (ae_im_resolventTransform_vertical_rnDeriv nu)]
      with x hx hg
    exact mul_left_cancel₀ Real.pi_ne_zero (tendsto_nhds_unique hx hg)
  have hi : IntegrableOn (fun x => (nu.rnDeriv volume x).toReal) K :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top nu K)
  have hm : (∫x in K,g x)≤nu.real K := by
    rw [integral_congr_ae heq]
    exact Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top nu K)
  refine ⟨heq,?_,hi.congr heq.symm,hm,hm.trans ?_⟩
  · filter_upwards [heq] with x hx
    rw [hx]
    exact ENNReal.toReal_nonneg
  · exact measureReal_mono (subset_univ K)

#print axioms ae_im_resolventTransform_vertical_rnDeriv
#print axioms integrable_boundary_density_and_mass_bound_of_cauchy_trace

end Cantor.InverseSpectral.DirectCauchy
