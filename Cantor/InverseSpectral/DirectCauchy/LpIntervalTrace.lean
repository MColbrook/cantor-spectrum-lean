module

public import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Actual interval-integral convergence from global Lp boundary convergence

Restriction decreases the actual seminorm. Canonical finite-measure
Lp-to-L1 convergence and the genuine integral-norm inequality control
every bounded interval, including reversed intervals. Integrability of
the slices is derived eventually from the stated seminorm convergence.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal Interval

theorem intervalIntegrable_of_global_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ→E} {p : ℝ≥0∞} (hf : MemLp f p volume) (hp : 1≤p) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  apply intervalIntegrable_iff.mpr
  exact ((hf.locallyIntegrable hp).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc

theorem tendsto_intervalIntegral_of_global_eLpNorm_sub {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} {F : ι→ℝ→E} {f : ℝ→E} {p : ℝ≥0∞}
    (hf : MemLp f p volume) (hp : 1≤p)
    (hconv : Tendsto (fun s => eLpNorm (fun x => F s x-f x) p volume) l (𝓝 0))
    (a b : ℝ) : Tendsto (fun s => ∫x in a..b,F s x) l (𝓝 (∫x in a..b,f x)) := by
  let m : Measure ℝ := volume.restrict (Ι a b)
  letI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr
    (measure_ne_top_of_subset uIoc_subset_uIcc isCompact_uIcc.measure_lt_top.ne)
  have hr : Tendsto (fun s => eLpNorm (fun x => F s x-f x) p m) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le)
      (fun s => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hL1 := TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm hp hr
  have hfinite := hconv.eventually_lt_const ENNReal.zero_lt_top
  have hfi := intervalIntegrable_of_global_memLp hf hp a b
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [hfinite,hL1.eventually (gt_mem_nhds hepsilon)] with s hs hsmall
  have hdiff : MemLp (fun x => F s x-f x) p volume := hs
  have hFs : MemLp (F s) p volume := by
    have heq : (fun x => F s x-f x)+f=F s := by
      funext x
      exact sub_add_cancel _ _
    exact heq ▸ hdiff.add hf
  have hFsi := intervalIntegrable_of_global_memLp hFs hp a b
  rw [dist_eq_norm,←intervalIntegral.integral_sub hFsi hfi]
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans_lt hsmall

theorem negative_real_trace_data_of_global_eLpNorm_sub {ι : Type*} {l : Filter ι}
    {F : ι→ℝ→ℂ} {f : ℝ→ℂ} {p : ℝ≥0∞} (hf : MemLp f p volume) (hp : 1≤p)
    (hconv : Tendsto (fun s => eLpNorm (fun x => F s x-f x) p volume) l (𝓝 0)) :
    LocallyIntegrable (fun x => -(f x).re) volume ∧
      ∀a b : ℝ,Tendsto (fun s => ∫x in a..b,-(F s x).re) l (𝓝 (∫x in a..b,-(f x).re)) := by
  have hfR : MemLp (fun x => -(f x).re) p volume := by
    simpa only [RCLike.re_eq_complex_re,Pi.neg_apply] using! hf.re.neg
  refine ⟨hfR.locallyIntegrable hp,?_⟩
  intro a b
  have ht := ((Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_intervalIntegral_of_global_eLpNorm_sub hf hp hconv a b))).neg
  have hproj (v : ℝ→ℂ) (hv : IntervalIntegrable v volume a b) :
      (∫x in a..b,-(v x).re)= -(∫x in a..b,v x).re := by
    rw [intervalIntegral.integral_neg]
    simpa only [Complex.reCLM_apply] using!
      congrArg Neg.neg (Complex.reCLM.intervalIntegral_comp_comm hv)
  rw [hproj f (intervalIntegrable_of_global_memLp hf hp a b)]
  apply ht.congr'
  filter_upwards [hconv.eventually_lt_const ENNReal.zero_lt_top] with s hs
  have hdiff : MemLp (fun x => F s x-f x) p volume := hs
  have hFs : MemLp (F s) p volume := by
    have heq : (fun x => F s x-f x)+f=F s := by
      funext x
      exact sub_add_cancel _ _
    exact heq ▸ hdiff.add hf
  exact (hproj (F s) (intervalIntegrable_of_global_memLp hFs hp a b)).symm

#print axioms intervalIntegrable_of_global_memLp
#print axioms tendsto_intervalIntegral_of_global_eLpNorm_sub
#print axioms negative_real_trace_data_of_global_eLpNorm_sub

end Cantor.InverseSpectral.DirectCauchy
