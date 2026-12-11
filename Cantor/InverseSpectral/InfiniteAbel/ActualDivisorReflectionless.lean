module

public import Cantor.InverseSpectral.InfiniteAbel.ActualDivisorPhase
public import Cantor.InverseSpectral.InfiniteAbel.ActualDivisorCauchy
public import Cantor.InverseSpectral.DirectCauchy.OriginalCauchyReflectionless
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.FiniteMeasureTrace
public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.PhaseTrace

/-! # Actual reflectionless traces of the constructed divisor probability

The original harmonic measure has a strictly positive pure-imaginary
nontangential trace. The genuine singular-measure Fatou theorem gives a
finite divisor-transform trace; the independently proved signed product
phase forces that trace to be pure imaginary and nonnegative. No
absolute continuity of the divisor probability is inferred here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem actual_divisor_probability_upper_reflectionless {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (theta : Divisors ℕ)
    (nu : ProbabilityMeasure ℝ)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z) :
    ∃g : ℝ→ℂ,AEStronglyMeasurable g volume ∧
      ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
        (g t).re=0 ∧ 0≤(g t).im ∧
          HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (g t) := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  obtain ⟨w,hwM,hwI,hw0,hwK,hwR,hwp,hwpos,hwtrace⟩ :=
    exists_actual_original_compact_cauchy_reflectionless hE hmin hU d.densityConstant_pos d.density mu hmu
  have hnu : (nu : Measure ℝ)≠0 := Measure.measure_univ_pos.mp (by simp)
  obtain ⟨g,hgM,hgtrace⟩ := CauchyTransform.exists_actual_finite_measure_cauchy_trace (nu : Measure ℝ) hnu
  refine ⟨g,hgM,?_⟩
  filter_upwards [hwpos,hwtrace,ae_restrict_of_ae hgtrace,
    d.actual_compact_divisor_unit_phase hE hmin hU theta] with t htpos htbase htprod htphase
  have hgNT : HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (g t) := by
    intro aperture ha
    exact (htprod (aperture+1)).mono_left (upperCone_filter_le_canonical t aperture)
  letI : (𝓝[upperNontangentialCone t 1] (t : ℂ)).NeBot :=
    (upper_vertical_tendsto_cone t zero_lt_one).neBot
  have hidentity : ∀ᶠz : ℂ in 𝓝[upperNontangentialCone t 1] (t : ℂ),
      resolventTransform (nu : Measure ℝ) z=
        (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
          resolventTransform (compactCauchyMeasure mu) z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hprod z hz.1.ne'
  have hbase : Tendsto (resolventTransform (compactCauchyMeasure mu))
      (𝓝[upperNontangentialCone t 1] (t : ℂ)) (𝓝 (((Real.pi*w t : ℝ) : ℂ)*I)) := by
    simpa only [ofReal_mul,mul_comm] using htbase.1 1 zero_lt_one
  have hdir := pure_imaginary_trace_of_positive_product_phase
    (mul_pos Real.pi_pos htpos) hbase (hgNT 1 zero_lt_one) hidentity (htphase 1 zero_lt_one)
  exact ⟨hdir.1,hdir.2,hgNT⟩

theorem exists_actual_reflectionless_divisor_probability {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta : Divisors ℕ) :
    ∃nu : ProbabilityMeasure ℝ,(nu : Measure ℝ) (compactSpectrum E)ᶜ=0 ∧
      (∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
        (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
          resolventTransform (compactCauchyMeasure mu) z) ∧
      ∃g : ℝ→ℂ,AEStronglyMeasurable g volume ∧
        ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
          (g t).re=0 ∧ 0≤(g t).im ∧
            HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (g t) := by
  obtain ⟨nu,hs,hprod⟩ := d.exists_actual_compact_divisor_probability hE hmin hU hmu hgap theta
  exact ⟨nu,hs,hprod,d.actual_divisor_probability_upper_reflectionless hE hmin hU hmu theta nu hprod⟩

#print axioms actual_divisor_probability_upper_reflectionless
#print axioms exists_actual_reflectionless_divisor_probability

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
