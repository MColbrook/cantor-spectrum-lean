module

public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.NontangentialImaginary
public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicDensity
public import Cantor.InverseSpectral.InfiniteAbel.CompactCauchy

/-! # The actual original compact Cauchy transform has the proved imaginary NT traces

The generic statement applies to any actual L1 density of the same
literal pushed measure. The original-set wrapper constructs that
density and its genuine p>1 gain from the proved actual harmonic-measure
density theorem. No L2 density, full complex trace or reflectionless
conclusion is assumed or asserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem ae_compact_cauchy_imaginary_two_sided_nt_of_density
    {K : Set ℝ} (mu : Measure K) [IsFiniteMeasure mu]
    {w : ℝ→ℝ} (hw : Integrable w volume) (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=compactCauchyMeasure mu) :
    ∀ᵐx : ℝ,∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ => (resolventTransform (compactCauchyMeasure mu) z).im)
        (𝓝[upperNontangentialCone x aperture] (x:ℂ)) (𝓝 (Real.pi*w x)) ∧
      Tendsto (fun z : ℂ => (resolventTransform (compactCauchyMeasure mu) z).im)
        (𝓝[lowerNontangentialCone x aperture] (x:ℂ)) (𝓝 (-(Real.pi*w x))) := by
  letI : IsFiniteMeasure (compactCauchyMeasure mu) := by
    change IsFiniteMeasure (mu.map Subtype.val)
    infer_instance
  exact ae_im_resolventTransform_two_sided_nontangential_of_density hw hw0 hrepr

theorem exists_actual_original_compact_cauchy_imaginary_nt {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hunbounded : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E))
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    ∃w : ℝ→ℝ,Measurable w ∧ Integrable w volume ∧ (∀t,0≤w t) ∧
      (∀t∉compactSpectrum E,w t=0) ∧
      volume.withDensity (fun t => ENNReal.ofReal (w t))=compactCauchyMeasure mu ∧
      (∃p : ℝ,1<p ∧ MemLp w (ENNReal.ofReal p) volume) ∧
      ∀ᵐx : ℝ,∀aperture : ℝ,0<aperture →
        Tendsto (fun z : ℂ => (resolventTransform (compactCauchyMeasure mu) z).im)
          (𝓝[upperNontangentialCone x aperture] (x:ℂ)) (𝓝 (Real.pi*w x)) ∧
        Tendsto (fun z : ℂ => (resolventTransform (compactCauchyMeasure mu) z).im)
          (𝓝[lowerNontangentialCone x aperture] (x:ℂ)) (𝓝 (-(Real.pi*w x))) := by
  letI : IsProbabilityMeasure mu := hmu.1
  obtain ⟨hac,w,p,A,hA,hwm,hwi,hw0,hwK,hrepr,hA1,hp,hwp⟩ :=
    actual_original_harmonic_measure_density hE hmin hunbounded hk hden mu hmu
  have hrepr' : volume.withDensity (fun t => ENNReal.ofReal (w t))=compactCauchyMeasure mu := by
    simpa only [compactCauchyMeasure] using hrepr
  refine ⟨w,hwm,hwi,hw0,hwK,hrepr',⟨p,hp,hwp⟩,?_⟩
  exact ae_compact_cauchy_imaginary_two_sided_nt_of_density mu hwi
    (Eventually.of_forall hw0) hrepr'

#print axioms ae_compact_cauchy_imaginary_two_sided_nt_of_density
#print axioms exists_actual_original_compact_cauchy_imaginary_nt

end Cantor.InverseSpectral.DirectCauchy
