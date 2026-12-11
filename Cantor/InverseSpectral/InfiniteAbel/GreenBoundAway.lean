module

public import Cantor.InverseSpectral.InfiniteAbel.GreenExteriorBound
public import Cantor.InverseSpectral.InfiniteAbel.OriginalRegularContinuity
public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenRegularPart

/-! # Genuine global Green bounds outside a pole neighborhood

The actual exterior bound and globally continuous regular part give a
bound off every positive-radius pole ball. Continuity of the inverse
coordinate map then gives its actual compact-coordinate counterpart.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem exists_originalGreen_bound_away {p : ℝ} (hp : (p : ℂ)∈(realCarrier E)ᶜ)
    {epsilon : ℝ} (he : 0<epsilon) :
    ∃M : ℝ,0≤M ∧ ∀z : ℂ,epsilon≤dist z (p : ℂ) → originalDenjoyGreen d.original p z≤M := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 zero_lt_one
  obtain ⟨R,M,hR,hM,hExt⟩ := exists_exterior_originalGreen_bound d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin d.densityConstant_pos hden0 p
  have hC := continuous_originalGreenRegularPart d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hp
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max M (B-Real.log epsilon),hM.trans (le_max_left _ _),fun z hz=>?_⟩
  by_cases hzR : R≤‖z‖
  · exact (hExt z hzR).trans (le_max_left _ _)
  · have hin : z∈closedBall (0 : ℂ) R := by
      simpa only [mem_closedBall,dist_zero_right] using (le_of_not_ge hzR)
    have hRB : originalGreenRegularPart d.original p z≤B :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB z hin)
    have hzp : z≠(p : ℂ) := by intro h;rw [h,dist_self] at hz;linarith
    have hLog : Real.log epsilon≤Real.log ‖z-(p : ℂ)‖ :=
      Real.log_le_log he (by simpa only [dist_eq_norm] using hz)
    have hReg := originalGreenRegularPart_of_ne d.original p hzp
    have hBound : originalDenjoyGreen d.original p z≤B-Real.log epsilon := by linarith
    exact hBound.trans (le_max_right _ _)

theorem exists_kelvinGreen_bound_away {p : ℝ} (hp0 : 0≤p) (hp : (p : ℂ)∈(realCarrier E)ᶜ)
    {delta : ℝ} (hd : 0<delta) :
    ∃M : ℝ,0≤M ∧ ∀w : ℂ,w≠0 → delta≤dist w (spectralCompactification p : ℂ) →
      originalDenjoyGreen d.original p (kelvinCoordinate w)≤M := by
  have hp1 : (p : ℂ)+1≠0 := by exact_mod_cast (by linarith : p+1≠0)
  have hc : ContinuousAt (fun z : ℂ=>(z+1)⁻¹) (p : ℂ) :=
    (continuousAt_id.add continuousAt_const).inv₀ hp1
  obtain ⟨epsilon,he,hsmall⟩ := Metric.continuousAt_iff.mp hc delta hd
  obtain ⟨M,hM,hBound⟩ := d.exists_originalGreen_bound_away hE hmin hU hp he
  refine ⟨M,hM,fun w hw0 hw=>hBound _ ?_⟩
  apply le_of_not_gt
  intro hn
  have h := hsmall hn
  have hEq : (kelvinCoordinate w+1)⁻¹=w := by simp only [kelvinCoordinate,sub_add_cancel,inv_inv]
  have hpEq : ((p : ℂ)+1)⁻¹=(spectralCompactification p : ℂ) := by
    simp only [spectralCompactification,ofReal_inv,ofReal_add,ofReal_one]
  rw [hEq,hpEq] at h
  exact not_lt_of_ge hw h

#print axioms exists_originalGreen_bound_away
#print axioms exists_kelvinGreen_bound_away

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
