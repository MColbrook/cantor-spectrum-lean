module

public import Cantor.InverseSpectral.InfiniteAbel.CriticalQuotientBoundary
public import Cantor.InverseSpectral.DirectCauchy.OriginalCauchyReflectionless

/-! # One actual integrable boundary trace for every finite critical norm

Finite Green sums have their proved full carrier limit zero. The actual
original Cauchy transform has two-sided reflectionless NT traces. Exact
finite pole cancellation therefore gives the same real trace pi*w for
every finite critical division on both vertical approaches.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem tendsto_criticalQuotientNorm_of_cauchy_norm {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (n : ℕ)
    {X : Type*} {l : Filter X} {z : X→ℂ} {t b : ℝ} (ht : t∈compactSpectrum E) (ht0 : t≠0)
    (hz : Tendsto z l (𝓝 (t : ℂ))) (hne : ∀ᶠs in l,(z s).im≠0)
    (hC : Tendsto (fun s=>‖resolventTransform (compactCauchyMeasure mu) (z s)‖) l (𝓝 b)) :
    Tendsto (fun s=>d.criticalQuotientNorm hE hmin hU mu n (z s)) l (𝓝 b) := by
  have hSum := (d.criticalGreenFiniteSum_full_carrier_zero hE hmin hU n ht ht0).comp hz
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp hSum
  have hlim := hC.mul hExp
  have hlim' : Tendsto (fun s=>‖resolventTransform (compactCauchyMeasure mu) (z s)‖*
      Real.exp (∑j∈Finset.range n,originalDenjoyGreen d.original (d.greenReference hE hmin hU j) (kelvinCoordinate (z s))))
      l (𝓝 b) := by simpa only [Real.exp_zero,mul_one,Function.comp_def] using hlim
  apply hlim'.congr'
  filter_upwards [hne] with s hs
  have hz0 : z s≠0 := fun h=>hs (by rw [h,zero_im])
  have hrefs (j : ℕ) (_hj : j<n) : z s≠(d.compactGreenReference hE hmin hU j : ℂ) := by
    intro h
    exact hs (by rw [h,ofReal_im])
  exact (d.criticalQuotientNorm_eq_raw hE hmin hU hmu n hz0 hrefs).symm

theorem exists_actual_common_criticalQuotient_trace {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    ∃trace : ℝ→ℝ,(∀t,0≤trace t) ∧ IntegrableOn trace (compactSpectrum E) ∧
      (∀n,∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
        Tendsto (fun eta : ℝ=>d.criticalQuotientNorm hE hmin hU mu n ((t : ℂ)+(eta : ℂ)*I))
          (𝓝[>] 0) (𝓝 (trace t))) ∧
      ∀n,∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
        Tendsto (fun eta : ℝ=>d.criticalQuotientNorm hE hmin hU mu n ((t : ℂ)-(eta : ℂ)*I))
          (𝓝[>] 0) (𝓝 (trace t)) := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  obtain ⟨w,hwM,hwI,hw0,hwK,hwR,hwp,hwpos,hwtrace⟩ :=
    exists_actual_original_compact_cauchy_reflectionless hE hmin hU d.densityConstant_pos d.density mu hmu
  have hzero : ∀ᵐ(t : ℝ)∂volume,t≠0 := by rw [ae_iff];simp
  have hTraces (n : ℕ) : ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun eta : ℝ=>d.criticalQuotientNorm hE hmin hU mu n ((t : ℂ)+(eta : ℂ)*I))
        (𝓝[>] 0) (𝓝 (Real.pi*w t)) ∧
      Tendsto (fun eta : ℝ=>d.criticalQuotientNorm hE hmin hU mu n ((t : ℂ)-(eta : ℂ)*I))
        (𝓝[>] 0) (𝓝 (Real.pi*w t)) := by
    filter_upwards [hwtrace,ae_restrict_of_ae hzero,
      ae_restrict_mem (isClosed_compactSpectrum hE hmin).measurableSet] with t ht ht0 htK
    have hUpper := upper_vertical_tendsto_cone t zero_lt_one
    have hLower := lower_vertical_tendsto_cone t zero_lt_one
    have hUC : Tendsto (fun eta : ℝ=>‖resolventTransform (compactCauchyMeasure mu) ((t : ℂ)+(eta : ℂ)*I)‖)
        (𝓝[>] 0) (𝓝 (Real.pi*w t)) := by
      simpa only [Function.comp_def,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos Real.pi_pos,abs_of_nonneg (hw0 t)] using ((ht.1 1 zero_lt_one).comp hUpper).norm
    have hLC : Tendsto (fun eta : ℝ=>‖resolventTransform (compactCauchyMeasure mu) ((t : ℂ)-(eta : ℂ)*I)‖)
        (𝓝[>] 0) (𝓝 (Real.pi*w t)) := by
      simpa only [Function.comp_def,norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos Real.pi_pos,abs_of_nonneg (hw0 t)] using ((ht.2 1 zero_lt_one).comp hLower).norm
    have hUNE : ∀ᶠeta : ℝ in 𝓝[>] 0,(((t : ℂ)+(eta : ℂ)*I)).im≠0 := by
      filter_upwards [self_mem_nhdsWithin] with eta he
      simpa only [add_im,ofReal_im,zero_add,mul_I_im,ofReal_re] using (ne_of_gt he)
    have hLNE : ∀ᶠeta : ℝ in 𝓝[>] 0,(((t : ℂ)-(eta : ℂ)*I)).im≠0 := by
      filter_upwards [self_mem_nhdsWithin] with eta he
      simpa only [sub_im,ofReal_im,zero_sub,mul_I_im,ofReal_re,neg_ne_zero] using (ne_of_gt he)
    exact ⟨d.tendsto_criticalQuotientNorm_of_cauchy_norm hE hmin hU hmu n htK ht0
        (hUpper.mono_right nhdsWithin_le_nhds) hUNE hUC,
      d.tendsto_criticalQuotientNorm_of_cauchy_norm hE hmin hU hmu n htK ht0
        (hLower.mono_right nhdsWithin_le_nhds) hLNE hLC⟩
  exact ⟨fun t=>Real.pi*w t,fun t=>mul_nonneg Real.pi_pos.le (hw0 t),
    (hwI.const_mul Real.pi).integrableOn,fun n=>(hTraces n).mono (fun t ht=>ht.1),
    fun n=>(hTraces n).mono (fun t ht=>ht.2)⟩

#print axioms tendsto_criticalQuotientNorm_of_cauchy_norm
#print axioms exists_actual_common_criticalQuotient_trace

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
