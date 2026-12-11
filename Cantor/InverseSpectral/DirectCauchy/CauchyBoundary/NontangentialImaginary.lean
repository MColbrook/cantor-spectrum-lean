module

public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.PoissonIdentity
public import Cantor.InverseSpectral.DirectCauchy.NontangentialClass
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic

/-! # Actual imaginary Cauchy boundary values from L1 density

Canonical Fatou holds on one full-measure set simultaneously for every
aperture. Each closed cone used by the paper's interface lies in the
canonical strict cone with aperture increased by one. Lower limits use
actual reflection of the real measure. No L2 or reflectionless premise
is used, and no claim about the full complex boundary value is made.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology ENNReal ComplexConjugate

theorem upperCone_filter_le_canonical (x aperture : ℝ) :
    𝓝[upperNontangentialCone x aperture] (x:ℂ)≤nontangentialFilter (aperture+1) x := by
  rw [nontangentialFilter_def]
  apply nhdsWithin_mono
  intro z hz
  apply mem_nontangentialCone.mpr
  refine ⟨hz.1,?_,ENNReal.ofReal_lt_top⟩
  nlinarith [hz.1,hz.2]

theorem conj_lowerCone_tendsto_upperCone (x aperture : ℝ) :
    Tendsto conj (𝓝[lowerNontangentialCone x aperture] (x:ℂ))
      (𝓝[upperNontangentialCone x aperture] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc := Complex.continuous_conj.tendsto (x:ℂ)
    simpa only [Complex.conj_ofReal] using hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    constructor
    · simpa only [Complex.conj_im] using neg_pos.mpr hz.1
    · simpa only [Complex.conj_re,Complex.conj_im] using hz.2

theorem ae_im_resolventTransform_upper_nontangential_of_density
    {nu : Measure ℝ} [IsFiniteMeasure nu] {w : ℝ→ℝ} (hw : Integrable w volume)
    (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu) :
    ∀ᵐx : ℝ,∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ => (resolventTransform nu z).im)
        (𝓝[upperNontangentialCone x aperture] (x:ℂ)) (𝓝 (Real.pi*w x)) := by
  have hwPi : Integrable (fun t => (w t:ℂ)) upperHalfPlanePoissonMeasure :=
    integrable_upperHalfPlanePoissonMeasure_of_integrable hw.ofReal
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun hwPi] with x hx
  intro aperture haperture
  have hreal := (Complex.continuous_re.continuousAt.tendsto.comp (hx (aperture+1))).const_mul Real.pi
  have ht := hreal.mono_left (upperCone_filter_le_canonical x aperture)
  simpa only [Function.comp_def,ofReal_re,im_resolventTransform_eq_pi_poisson_function hw hw0 hrepr] using ht

theorem ae_im_resolventTransform_lower_nontangential_of_density
    {nu : Measure ℝ} [IsFiniteMeasure nu] {w : ℝ→ℝ} (hw : Integrable w volume)
    (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu) :
    ∀ᵐx : ℝ,∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ => (resolventTransform nu z).im)
        (𝓝[lowerNontangentialCone x aperture] (x:ℂ)) (𝓝 (-(Real.pi*w x))) := by
  filter_upwards [ae_im_resolventTransform_upper_nontangential_of_density hw hw0 hrepr] with x hx
  intro aperture haperture
  have ht := (hx aperture haperture).comp (conj_lowerCone_tendsto_upperCone x aperture)
  have hn := ht.neg
  simpa only [Function.comp_def,nu.resolventTransform_conj,Complex.conj_im,neg_neg] using hn

theorem ae_im_resolventTransform_two_sided_nontangential_of_density
    {nu : Measure ℝ} [IsFiniteMeasure nu] {w : ℝ→ℝ} (hw : Integrable w volume)
    (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu) :
    ∀ᵐx : ℝ,∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ => (resolventTransform nu z).im)
        (𝓝[upperNontangentialCone x aperture] (x:ℂ)) (𝓝 (Real.pi*w x)) ∧
      Tendsto (fun z : ℂ => (resolventTransform nu z).im)
        (𝓝[lowerNontangentialCone x aperture] (x:ℂ)) (𝓝 (-(Real.pi*w x))) := by
  filter_upwards [ae_im_resolventTransform_upper_nontangential_of_density hw hw0 hrepr,
    ae_im_resolventTransform_lower_nontangential_of_density hw hw0 hrepr] with x hxU hxL aperture ha
  exact ⟨hxU aperture ha,hxL aperture ha⟩

#print axioms upperCone_filter_le_canonical
#print axioms conj_lowerCone_tendsto_upperCone
#print axioms ae_im_resolventTransform_upper_nontangential_of_density
#print axioms ae_im_resolventTransform_lower_nontangential_of_density
#print axioms ae_im_resolventTransform_two_sided_nontangential_of_density

end Cantor.InverseSpectral.DirectCauchy
