module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenLocalBound
public import Cantor.InverseSpectral.InfiniteAbel.LocalClosedBoundaryDecay
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenHarmonic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual homogeneous boundary limits of the original-domain Green kernel

A single local logarithmic bound works for every finite Green stage.
Each stage is genuinely subharmonic through the original spectral
carrier, where it is zero. Homogeneity gives a common geometric decay;
passing to the actual supremum gives the zero boundary limit of the
original Green kernel. No boundary regularity is added as an assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)

include ha hb

theorem originalGreenStage_zero_on_original (hmin : IsLeast E 0) (p : ℝ) (n : ℕ)
    {z : ℂ} (hz : z ∈ realCarrier E) : originalGreenStage D p n z = 0 := by
  classical
  unfold originalGreenStage
  split_ifs
  · exact (D n).finiteDenjoyGreen_eq_zero_on_carrier p ⟨hz.1,
      labeled_prefix_bands_contains_original hmin enum D labels ha hb n hz.2⟩
  · rfl

theorem originalGreenStages_boundary_modulus (hE : IsClosed E) (hmin : IsLeast E 0)
    {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (p : ℝ) {c : ℝ} (hc : c ∈ E) (hcp : (c : ℂ) ≠ (p : ℂ))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ n : ℕ, ∀ z : ℂ, ‖z-(c : ℂ)‖ ≤ delta →
      |originalGreenStage D p n z| < epsilon := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  obtain ⟨R, hR, hRp, M, hM, hbound⟩ :=
    originalGreenStages_common_local_bound enum D labels ha hb hE hmin hk hden0 p hcp
  have havoid : closedBall (c : ℂ) R ⊆ {(p : ℂ)}ᶜ := by
    intro z hz hzp
    change z = (p : ℂ) at hzp
    have hnorm : ‖z-(c : ℂ)‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have : ‖(c : ℂ)-(p : ℂ)‖ ≤ R := by simpa only [hzp, norm_sub_rev] using hnorm
    exact hRp.not_ge this
  have hdecay (n m : ℕ) (z : ℂ) (hz : ‖z-(c : ℂ)‖ ≤ R/(8 : ℝ)^m) :
      originalGreenStage D p n z ≤ M*(1-Real.log 2/densityBarrierDenominator kappa)^m := by
    have hstage := subharmonicOn_originalGreenStage D p n
    exact local_closed_homogeneous_boundary_decay hE hR hk hk1 (hden c hc)
      (hstage.mono (ball_subset_closedBall.trans havoid))
      (hstage.continuousOn.mono havoid)
      (fun ξ hξ _ => originalGreenStage_zero_on_original enum D labels ha hb hmin p n hξ)
      hM (hbound n) m z hz
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator kappa
  have hq : q ∈ Ioo (0 : ℝ) 1 := densityBarrier_contraction_mem_Ioo hk hk1
  have hpow : Tendsto (fun m : ℕ => M*q^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul M
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hpow).2 epsilon hepsilon).exists
  refine ⟨R/(8 : ℝ)^m, by positivity, fun n z hz => ?_⟩
  rw [abs_of_nonneg (originalGreenStage_nonneg D p n z)]
  exact (hdecay n m z hz).trans_lt hm

theorem originalDenjoyGreen_tendsto_zero_on_original (hE : IsClosed E) (hmin : IsLeast E 0)
    {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (p : ℝ) {c : ℝ} (hc : c ∈ E) (hcp : (c : ℂ) ≠ (p : ℂ)) :
    Tendsto (originalDenjoyGreen D p) (𝓝 (c : ℂ)) (𝓝 0) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hmod⟩ := originalGreenStages_boundary_modulus enum D labels ha hb
    hE hmin hk hk1 hden p hc hcp (half_pos hepsilon)
  filter_upwards [ball_mem_nhds (c : ℂ) hdelta] with z hz
  have hdist : ‖z-(c : ℂ)‖ ≤ delta := by
    exact (by simpa only [mem_ball, dist_eq_norm] using hz : ‖z-(c : ℂ)‖ < delta).le
  have hle : originalDenjoyGreen D p z ≤ epsilon/2 := by
    apply ciSup_le
    intro n
    exact (le_abs_self _).trans (hmod n z hdist).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 p z)]
  exact hle.trans_lt (half_lt_self hepsilon)

theorem continuousAt_originalDenjoyGreen (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) {z : ℂ} (hz : z ≠ (p : ℂ)) :
    ContinuousAt (originalDenjoyGreen D p) z := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  by_cases hzE : z ∈ realCarrier E
  · rw [ContinuousAt, originalDenjoyGreen_zero_on_original enum D labels ha hb hmin p hzE]
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzE.1])
    have hzp : (z.re : ℂ) ≠ (p : ℂ) := by simpa only [← hzr] using hz
    simpa only [← hzr] using originalDenjoyGreen_tendsto_zero_on_original enum D labels ha hb
      hE hmin hk hk1 hden p hzE.2 hzp
  · exact (harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0
      hp z ⟨hzE, hz⟩).1.continuousAt

theorem continuousOn_originalDenjoyGreen (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    ContinuousOn (originalDenjoyGreen D p) {(p : ℂ)}ᶜ :=
  fun _ hz => (continuousAt_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden hp hz).continuousWithinAt

#print axioms originalGreenStage_zero_on_original
#print axioms originalGreenStages_boundary_modulus
#print axioms originalDenjoyGreen_tendsto_zero_on_original
#print axioms continuousAt_originalDenjoyGreen
#print axioms continuousOn_originalDenjoyGreen

end Cantor.InverseSpectral.InfiniteAbel
