module

public import Cantor.InverseSpectral.HomogeneousPW.LogBathtub
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic

/-! # Actual bounded real-boundary logarithmic potentials

The literal logarithmic integral is finite at every complex point for a
bounded measurable set of real boundary points. The real bathtub bound
gives its global complex lower bound. No capacity or Green comparison
is assumed in these analytic inequalities.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti Metric Bornology Filter
open scoped Topology ENNReal

def boundaryLogIntegral (A : Set ℝ) (z : ℂ) : ℝ := ∫x in A,Real.log ‖z-(x:ℂ)‖

def boundaryLogPotential (A : Set ℝ) (z : ℂ) : ℝ := boundaryLogIntegral A z/volume.real A

theorem integrableOn_boundary_log {A : Set ℝ} (hA : MeasurableSet A) (hb : IsBounded A) (z : ℂ) :
    IntegrableOn (fun x : ℝ=>Real.log ‖z-(x:ℂ)‖) A := by
  by_cases him : z.im=0
  · have hzr : (z.re:ℂ)=z := by simpa only [him,ofReal_zero,zero_mul,add_zero] using re_add_im z
    rw [←hzr]
    simpa only [←ofReal_sub,norm_real,Real.norm_eq_abs] using
      ((locallyIntegrable_log_norm_sub (μ:=volume) z.re).integrableOn_isCompact hb.isCompact_closure).mono_set subset_closure
  · let μ : Measure ℝ := volume.restrict A
    haveI : IsFiniteMeasure μ := ⟨by simpa only [μ,Measure.restrict_apply_univ] using hb.measure_lt_top⟩
    have hs : μ.restrict (closure A)=μ := Measure.restrict_eq_self_of_ae_mem
      (ae_restrict_of_forall_mem hA (fun x hx=>subset_closure hx))
    exact Measure.integrable_log_norm_sub_of_im_ne_zero μ hb.isCompact_closure hs him

theorem boundaryLogPotential_lower {A : Set ℝ} (hA : MeasurableSet A) (hb : IsBounded A)
    (hm : 0<volume.real A) (z : ℂ) :
    Real.log (volume.real A/2)-1≤boundaryLogPotential A z := by
  have hreal : IntegrableOn (fun x=>Real.log |z.re-x|) A := by
    simpa only [Real.norm_eq_abs] using
      ((locallyIntegrable_log_norm_sub (μ:=volume) z.re).integrableOn_isCompact hb.isCompact_closure).mono_set subset_closure
  have hne : ∀ᵐx : ℝ∂volume,x≠z.re := by
    rw [ae_iff]
    simpa using (measure_singleton z.re : volume ({z.re}:Set ℝ)=0)
  have hcomp : (∫x in A,Real.log |z.re-x|)≤boundaryLogIntegral A z := by
    apply integral_mono_ae hreal (integrableOn_boundary_log hA hb z)
    filter_upwards [ae_restrict_of_ae hne] with x hx
    apply Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hx.symm))
    simpa only [sub_re,ofReal_re] using abs_re_le_norm (z-(x:ℂ))
  rw [boundaryLogPotential,le_div_iff₀ hm]
  have hbase : (Real.log (volume.real A/2)-1)*volume.real A≤∫x in A,Real.log |z.re-x| := by
    simpa only [mul_comm] using integral_log_abs_bathtub_lower hA hb hm z.re
  exact hbase.trans hcomp

theorem boundaryLogPotential_le_log_of_distance_le {A : Set ℝ} (hA : MeasurableSet A)
    (hb : IsBounded A) (hm : 0<volume.real A) {z : ℂ} {B : ℝ} (hB : 0<B)
    (hbound : ∀x∈A,‖z-(x:ℂ)‖≤B) : boundaryLogPotential A z≤Real.log B := by
  have hfinite : volume A≠∞ := ne_of_lt hb.measure_lt_top
  have hne : ∀ᵐx : ℝ∂volume,x≠z.re := by
    rw [ae_iff]
    simpa using (measure_singleton z.re : volume ({z.re}:Set ℝ)=0)
  have hcomp : boundaryLogIntegral A z≤volume.real A*Real.log B := by
    rw [←smul_eq_mul,←setIntegral_const]
    apply integral_mono_ae (integrableOn_boundary_log hA hb z) (integrableOn_const hfinite)
    filter_upwards [ae_restrict_of_ae hne,ae_restrict_mem hA] with x hx hxA
    have hn : 0<‖z-(x:ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he=>hx (by
      have hre := congrArg Complex.re he
      simpa only [ofReal_re] using hre.symm)))
    exact Real.log_le_log hn (hbound x hxA)
  rw [boundaryLogPotential,div_le_iff₀ hm]
  simpa only [mul_comm] using hcomp

theorem log_lower_le_boundaryLogPotential {A : Set ℝ} (hA : MeasurableSet A)
    (hb : IsBounded A) (hm : 0<volume.real A) {z : ℂ} {B : ℝ} (hB : 0<B)
    (hbound : ∀x∈A,B≤‖z-(x:ℂ)‖) : Real.log B≤boundaryLogPotential A z := by
  have hfinite : volume A≠∞ := ne_of_lt hb.measure_lt_top
  have hcomp : volume.real A*Real.log B≤boundaryLogIntegral A z := by
    rw [←smul_eq_mul,←setIntegral_const]
    apply integral_mono_ae (integrableOn_const hfinite) (integrableOn_boundary_log hA hb z)
    filter_upwards [ae_restrict_mem hA] with x hxA
    exact Real.log_le_log hB (hbound x hxA)
  rw [boundaryLogPotential,le_div_iff₀ hm]
  simpa only [mul_comm] using hcomp

#print axioms integrableOn_boundary_log
#print axioms boundaryLogPotential_lower
#print axioms boundaryLogPotential_le_log_of_distance_le
#print axioms log_lower_le_boundaryLogPotential

end Cantor.InverseSpectral.HomogeneousPW
