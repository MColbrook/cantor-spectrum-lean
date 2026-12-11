module

public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.SetDomination

/-! # Set domination removes every singular part

A volume-null set leaves the carrier volume in each ball unchanged.
Domination therefore prevents it from filling almost all of a small
mu-ball. Gouëzel's genuine Besicovitch density theorem for the arbitrary
finite measure mu gives the contradiction. No absolute-continuity or
Radon--Nikodym-density assumption is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

variable {K : Set ℝ} {mu : Measure ℝ} [IsFiniteMeasure mu] {C kappa : ℝ}

theorem null_set_closedBall_deficit (hK : MeasurableSet K) (hC : 0 ≤ C)
    (hden : ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      kappa*r ≤ volume.real (K ∩ ball c r))
    (hdom : HasBallMeasureDomination K mu C) {S : Set ℝ}
    (hS : MeasurableSet S) (hSzero : volume S = 0) {c r : ℝ}
    (hc : c ∈ K) (hr : 0 < r) (hr1 : r ≤ 1/2) :
    kappa * mu.real (closedBall c r) ≤ 2*C*mu.real (closedBall c r \ S) := by
  let F : Set ℝ := (K ∩ closedBall c r) \ S
  have hF : MeasurableSet F := (hK.inter measurableSet_closedBall).diff hS
  have hFsub : F ⊆ ball c (2*r) := by
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx.1.2).trans_lt (by linarith))
  have hvol : kappa*r ≤ volume.real (K ∩ F) := by
    have heq : K ∩ F = (K ∩ closedBall c r) \ S := by dsimp [F]; aesop
    rw [heq, measureReal_sdiff_null (by simpa only [Measure.real, hSzero, ENNReal.toReal_zero])
      (by rw [hSzero]; exact ENNReal.zero_ne_top)]
    exact (hden c hc r hr (by linarith)).trans
      (measureReal_mono (inter_subset_inter_right K ball_subset_closedBall)
        (measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne))
  have hmass : mu.real (closedBall c r) ≤ mu.real (ball c (2*r)) :=
    measureReal_mono (closedBall_subset_ball (by linarith))
  have hFmass : mu.real F ≤ mu.real (closedBall c r \ S) :=
    measureReal_mono (fun _ hx => ⟨hx.1.2, hx.2⟩)
  have htest := hdom c hc (2*r) (by linarith) (by linarith) F hF hFsub
  have hprod : kappa*r*mu.real (closedBall c r) ≤
      C*(2*r)*mu.real (closedBall c r \ S) := by
    calc
      _ ≤ volume.real (K ∩ F)*mu.real (ball c (2*r)) :=
        mul_le_mul hvol hmass (measureReal_nonneg) (measureReal_nonneg)
      _ ≤ C*(2*r)*mu.real F := by simpa only [mul_comm] using htest
      _ ≤ _ := mul_le_mul_of_nonneg_left hFmass (by positivity)
  apply (mul_le_mul_iff_right₀ hr).mp
  nlinarith [hprod]

theorem absolutelyContinuous_of_ball_measure_domination
    (hK : MeasurableSet K) (hmu : ∀ᵐ x ∂mu, x ∈ K)
    (hC : 0 < C) (hkappa : 0 < kappa)
    (hden : ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      kappa*r ≤ volume.real (K ∩ ball c r))
    (hdom : HasBallMeasureDomination K mu C) : mu ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hSzero
  have hratio (c : ℝ) (hc : c ∈ K) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/2) :
      mu.real (S ∩ closedBall c r) / mu.real (closedBall c r) ≤ 2*C/(2*C+kappa) := by
    have hdef := null_set_closedBall_deficit hK hC.le hden hdom hS hSzero hc hr hr1
    have hpart := measureReal_inter_add_sdiff (μ:=mu) (s:=closedBall c r) hS
    rw [inter_comm] at hpart
    have hsub : mu.real (S ∩ closedBall c r) ≤ mu.real (closedBall c r) :=
      measureReal_mono inter_subset_right
    by_cases hz : mu.real (closedBall c r) = 0
    · simp only [hz, div_zero]
      positivity
    · have hp : 0 < mu.real (closedBall c r) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
      apply (div_le_div_iff₀ hp (by positivity : 0 < 2*C+kappa)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsub hkappa.le]
  have hnot : ∀ᵐ x ∂mu, x ∉ S := by
    filter_upwards [hmu, Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet mu hS] with c hc hd
    intro hcS
    have hd' : Tendsto (fun r : ℝ => mu.real (S ∩ closedBall c r) / mu.real (closedBall c r))
        (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      simp only [indicator_of_mem hcS, Pi.one_apply] at hd
      have h := (ENNReal.tendsto_toReal (a:=(1:ℝ≥0∞)) (by norm_num)).comp hd
      simpa only [indicator_of_mem hcS, Pi.one_apply, ENNReal.toReal_one,
        ENNReal.toReal_div, Measure.real, Function.comp_def] using h
    have hbound : (1 : ℝ) ≤ 2*C/(2*C+kappa) := by
      apply le_of_tendsto hd'
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with r hr
      exact hratio c hc hr.1 hr.2
    have hstrict : 2*C/(2*C+kappa) < 1 :=
      (div_lt_one (by positivity : 0 < 2*C+kappa)).mpr (by linarith)
    exact hstrict.not_ge hbound
  simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hnot

#print axioms null_set_closedBall_deficit
#print axioms absolutelyContinuous_of_ball_measure_domination

end Cantor.InverseSpectral.DirectCauchy
