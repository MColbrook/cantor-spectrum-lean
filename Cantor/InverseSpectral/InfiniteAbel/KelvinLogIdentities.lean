module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinCoordinates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas

/-! # Exact logarithmic cancellation under the physical compactification

These are ordinary principal real logarithms of positive norms. The
identity cancels the genuine Green pole after Kelvin inversion, and the
whole-plane logarithmic tail fixes its exact normalization at infinity.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter Metric Set
open scoped Topology

def compactLogPole (x : ℝ) : ℝ := x⁻¹-1

theorem compactLogPole_lt_negative_one {x : ℝ} (hx : x<0) : compactLogPole x< -1 := by
  have hpos : 0<(-x)⁻¹ := inv_pos.mpr (neg_pos.mpr hx)
  rw [inv_neg] at hpos
  have hinv : x⁻¹<0 := by linarith
  dsimp only [compactLogPole]
  linarith

theorem kelvinCoordinate_injective {w z : ℂ} (h : kelvinCoordinate w=kelvinCoordinate z) : w=z := by
  have hi : w⁻¹=z⁻¹ := by
    have h' := congrArg (fun t : ℂ=>t+1) h
    simpa only [kelvinCoordinate,sub_add_cancel] using h'
  exact inv_injective hi

theorem log_norm_kelvin_sub {w z : ℂ} (hw : w≠0) (hz : z≠0) (hwz : w≠z) :
    Real.log ‖w-z‖-Real.log ‖kelvinCoordinate w-kelvinCoordinate z‖=
      Real.log ‖w‖+Real.log ‖z‖ := by
  have hdiff : kelvinCoordinate w-kelvinCoordinate z=(z-w)/(w*z) := by
    dsimp only [kelvinCoordinate]
    field_simp [hw,hz]
    <;> ring
  have hnum : ‖z-w‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwz.symm)
  have hden : ‖w*z‖≠0 := norm_ne_zero_iff.mpr (mul_ne_zero hw hz)
  rw [hdiff,norm_div,Real.log_div hnum hden,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hz),norm_sub_rev z w]
  ring

theorem tendsto_log_norm_sub_log_norm_cobounded (z : ℂ) :
    Tendsto (fun w : ℂ=>Real.log ‖w-z‖-Real.log ‖w‖) (cobounded ℂ) (𝓝 0) := by
  have hi : Tendsto (fun w : ℂ=>z*w⁻¹) (cobounded ℂ) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv₀_cobounded (α := ℂ)).const_mul z
  have hrat : Tendsto (fun w : ℂ=>1-z*w⁻¹) (cobounded ℂ) (𝓝 1) := by
    simpa only [sub_zero] using hi.const_sub (1 : ℂ)
  have hlog : Tendsto (fun w : ℂ=>Real.log ‖1-z*w⁻¹‖) (cobounded ℂ) (𝓝 0) := by
    have hnorm : Tendsto (fun w : ℂ=>‖1-z*w⁻¹‖) (cobounded ℂ) (𝓝 (1 : ℝ)) := by
      simpa only [norm_one] using hrat.norm
    simpa only [Function.comp_def,Real.log_one] using (Real.continuousAt_log (by norm_num : (1 : ℝ)≠0)).tendsto.comp hnorm
  apply hlog.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0,
    tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖z‖] with w hw0 hwz
  have hw : w≠0 := norm_pos_iff.mp hw0
  have hwz' : w≠z := by intro heq;rw [heq] at hwz;exact (lt_irrefl _ hwz)
  have hfactor : w-z=w*(1-z*w⁻¹) := by field_simp [hw]
  have hsecond : 1-z*w⁻¹≠0 := by
    intro heq
    have h0 : w-z=0 := by rw [hfactor,heq,mul_zero]
    exact hwz' (sub_eq_zero.mp h0)
  rw [hfactor,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hsecond)]
  ring

#print axioms compactLogPole_lt_negative_one
#print axioms kelvinCoordinate_injective
#print axioms log_norm_kelvin_sub
#print axioms tendsto_log_norm_sub_log_norm_cobounded

end Cantor.InverseSpectral.InfiniteAbel
