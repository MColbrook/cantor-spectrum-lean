module

public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.ActualModulus
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.PickNonzeroTrace

/-! # The actual source boundary values are nonzero almost everywhere

Strict Pick gives a nonzero finite Cauchy trace even for a measure with
singular part. Actual pure-imaginary reflectionless traces identify its
imaginary part with the literal RN density. Positivity follows rather
than being postulated. The actual source modulus then gives nonzero
upper and lower source traces for the same probability witness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem cauchyRNDensity_pos_of_reflectionless_trace {K : Set ℝ}
    (nu : Measure ℝ) [IsFiniteMeasure nu] (hnu : nu≠0) {g : ℝ→ℂ}
    (hg : ∀ᵐt∂volume.restrict K,(g t).re=0 ∧ 0≤(g t).im ∧
      HasUpperNontangentialTrace (resolventTransform nu) t (g t)) :
    ∀ᵐt∂volume.restrict K,0<cauchyRNDensity nu t := by
  obtain ⟨f,hfM,hf⟩ := CauchyTransform.exists_actual_finite_measure_cauchy_nonzero_trace nu hnu
  filter_upwards [hg,ae_restrict_of_ae hf,
    ae_restrict_of_ae (ae_im_resolventTransform_vertical_rnDeriv nu)] with t ht htf hRN
  have hgf := (htf.2 (1+1)).mono_left (upperCone_filter_le_canonical t 1)
  have hVf := hgf.comp (upper_vertical_tendsto_cone t zero_lt_one)
  have hVg := (ht.2.2 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one)
  have hEq : g t=f t := tendsto_nhds_unique hVg hVf
  have hgne : g t≠0 := hEq ▸ htf.1
  have him : 0<(g t).im := by
    apply lt_of_le_of_ne ht.2.1
    intro heq
    apply hgne
    apply Complex.ext
    · simpa only [zero_re] using ht.1
    · simpa only [zero_im] using heq.symm
  have hImag : (g t).im=Real.pi*cauchyRNDensity nu t :=
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hVg) hRN
  have hpos : 0<Real.pi*cauchyRNDensity nu t := hImag ▸ him
  exact pos_of_mul_pos_right hpos Real.pi_pos.le

#print axioms cauchyRNDensity_pos_of_reflectionless_trace

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem actual_divisor_cauchyRNDensity_pos {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (theta : Divisors ℕ)
    (nu : ProbabilityMeasure ℝ)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z) :
    ∀ᵐt∂volume.restrict (compactSpectrum E),0<cauchyRNDensity (nu : Measure ℝ) t := by
  obtain ⟨g,hgM,hg⟩ := d.actual_divisor_probability_upper_reflectionless hE hmin hU hmu theta nu hprod
  exact cauchyRNDensity_pos_of_reflectionless_trace (nu : Measure ℝ)
    (Measure.measure_univ_pos.mp (by simp)) hg

theorem actual_sourceCompactBranch_trace_ne_zero {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (theta : Divisors ℕ)
    (nu : ProbabilityMeasure ℝ)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    {w : ℝ→ℝ} {fplus fminus : ℝ→ℂ}
    (hw : ∀ᵐt∂volume.restrict (compactSpectrum E),0<w t)
    (hmod : ∀ᵐt∂volume.restrict (compactSpectrum E),
      ‖fplus t‖^2=cauchyRNDensity (nu : Measure ℝ) t/w t ∧
      ‖fminus t‖^2=cauchyRNDensity (nu : Measure ℝ) t/w t) :
    ∀ᵐt∂volume.restrict (compactSpectrum E),fplus t≠0 ∧ fminus t≠0 := by
  filter_upwards [hw,hmod,d.actual_divisor_cauchyRNDensity_pos hE hmin hU hmu theta nu hprod]
    with t htw htm htnu
  have hquot := div_pos htnu htw
  constructor
  · intro hf
    rw [hf,norm_zero,zero_pow (by norm_num)] at htm
    linarith [htm.1]
  · intro hf
    rw [hf,norm_zero,zero_pow (by norm_num)] at htm
    linarith [htm.2]

#print axioms actual_divisor_cauchyRNDensity_pos
#print axioms actual_sourceCompactBranch_trace_ne_zero

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
