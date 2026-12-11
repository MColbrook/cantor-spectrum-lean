module

public import Cantor.Operators.GreenBoundaryControl

/-! # Actual zero spectral-boundary limit of the unbounded Green function

A local closed ball avoids the actual pole. The literal slit-ray majorant
bounds all truncations there. Actual Perron barriers give a comparison
uniform in every sufficiently large radius; monotonicity includes all
initial stages. Thus the supremum has a proved zero boundary limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open Cantor.Operators
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteDenjoyGreen_tendsto_zero {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain)
    {ξ : ℂ} (hξ : ξ∈D.complexFiniteBands) :
    Tendsto (D.finiteDenjoyGreen p) (𝓝 ξ) (𝓝 0) := by
  classical
  have hξp : ξ≠(p:ℂ) := fun h=>hp (h ▸ hξ)
  let r := dist ξ (p:ℂ)/2
  have hr : 0<r := half_pos (dist_pos.mpr hξp)
  let K := closedBall ξ r
  let U := ball ξ r\D.complexFiniteBands
  have hUK : closure U⊆K := (closure_mono diff_subset).trans closure_ball_subset_closedBall
  have hKp : ∀z∈K,z≠(p:ℂ) := by
    intro z hz hzp
    subst z
    have hdist := mem_closedBall.mp hz
    rw [dist_comm] at hdist
    dsimp [r] at hdist
    linarith [dist_pos.mpr hξp]
  have hRayC : ContinuousOn (rayGreen D.finalBandRayStart p) K := by
    apply (continuous_rayGreenCorrection (D.real_pole_lt_finalBandRayStart hp)).continuousOn.sub
    intro z hz
    exact (continuousAt_poleLog (hKp z hz)).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall ξ r).image_of_continuousOn hRayC).isBounded.bddAbove
  let M0 := max M 0
  have hM0 : 0≤M0 := le_max_right _ _
  have hRayBound : ∀z∈K,rayGreen D.finalBandRayStart p z≤M0 := by
    intro z hz
    exact (hM ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  obtain ⟨W,hWc,hWξ,hWnonneg,m,hm,hcontrol⟩ := D.cutBall_barrier_control hξ hr
  have hC : 0≤M0/m := div_nonneg hM0 hm.le
  obtain ⟨n0,hn0⟩ := exists_nat_gt (‖ξ‖+r)
  have hKball : ∀n : ℕ,n0≤n→K⊆ball (0:ℂ) (denjoyGreenRadius p n) := by
    intro n hn z hz
    rw [mem_ball,dist_zero_right]
    have hdist : ‖z-ξ‖≤r := by simpa only [dist_eq_norm] using mem_closedBall.mp hz
    have hnorm := norm_le_norm_sub_add z ξ
    have hncast : (n0:ℝ)≤n := by exact_mod_cast hn
    dsimp [denjoyGreenRadius]
    linarith [norm_nonneg (p:ℂ)]
  have hupper (n : ℕ) (hn : n0≤n) :
      ∀z∈closure U,perronGreen (D.boundedDenjoyDomain (denjoyGreenRadius p n)) (p:ℂ) z≤(M0/m)*W z := by
    let Ω := D.boundedDenjoyDomain (denjoyGreenRadius p n)
    have hΩo := D.isOpen_boundedDenjoyDomain (denjoyGreenRadius p n)
    have hΩb := D.isBounded_boundedDenjoyDomain (denjoyGreenRadius p n)
    have hpΩ := D.real_pole_mem_boundedDenjoy hp n
    have hUΩ : U⊆Ω := fun z hz=>⟨hKball n hn (ball_subset_closedBall hz.1),hz.2⟩
    have hclΩ : closure U⊆closure Ω := closure_mono hUΩ
    have hGc : ContinuousOn (perronGreen Ω (p:ℂ)) (closure U) := by
      apply ((continuousOn_perronSolution hΩo hΩb (D.boundedDenjoyDomain_barriers _)
        (continuousOn_poleLog_frontier hΩo hpΩ)).mono hclΩ).sub
      intro z hz
      exact (continuousAt_poleLog (hKp z (hUK hz))).continuousWithinAt
    have hGh : HarmonicOnNhd (perronGreen Ω (p:ℂ)) U := by
      intro z hz
      exact harmonicOnNhd_perronGreen hΩo hΩb hpΩ z ⟨hUΩ hz,hKp z (ball_subset_closedBall hz.1)⟩
    apply hcontrol hM0 hGh hGc
    · intro z hz hzE
      have hfr : z∈frontier Ω := by
        rw [hΩo.frontier_eq]
        exact ⟨hclΩ (frontier_subset_closure hz),fun hzΩ=>hzΩ.2 hzE⟩
      obtain ⟨w,hw⟩ := D.boundedDenjoyDomain_barriers _ z hfr
      exact (perronGreen_eq_zero_of_isBarrier hΩo hΩb hpΩ hfr hw).le
    · intro z hz _
      exact (perronGreen_le_rayGreen hΩo hΩb (D.real_pole_lt_finalBandRayStart hp) hpΩ
        (fun w hw hwray=>hw.2 (D.realRay_finalBandRayStart_subset hwray))
        (hclΩ (frontier_subset_closure hz))).trans (hRayBound z (hUK (frontier_subset_closure hz)))
  have hsup : ∀z∈ball ξ r,D.finiteDenjoyGreen p z≤(M0/m)*W z := by
    intro z hz
    apply ciSup_le
    intro n
    apply (D.denjoyGreenStage_mono hp z (Nat.le_add_right n n0)).trans
    by_cases hzE : z∈D.complexFiniteBands
    · have hnot : ¬(z∈D.boundedDenjoyDomain (denjoyGreenRadius p (n+n0)) ∧ z≠(p:ℂ)) :=
        fun h=>h.1.2 hzE
      simpa only [denjoyGreenStage,if_neg hnot] using mul_nonneg hC (hWnonneg z)
    · have hn : n0≤n+n0 := Nat.le_add_left _ _
      have hzΩ : z∈D.boundedDenjoyDomain (denjoyGreenRadius p (n+n0)) :=
        ⟨hKball _ hn (ball_subset_closedBall hz),hzE⟩
      have hzp := hKp z (ball_subset_closedBall hz)
      simpa only [denjoyGreenStage,if_pos (show z∈D.boundedDenjoyDomain (denjoyGreenRadius p (n+n0)) ∧ z≠(p:ℂ) from ⟨hzΩ,hzp⟩)]
        using hupper (n+n0) hn z (subset_closure ⟨hz,hzE⟩)
  have hlim : Tendsto (fun z=>(M0/m)*W z) (𝓝 ξ) (𝓝 0) := by
    simpa only [hWξ,mul_zero] using (hWc.tendsto ξ).const_mul (M0/m)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall (D.finiteDenjoyGreen_nonneg hp)
  · filter_upwards [Metric.ball_mem_nhds ξ hr] with z hz
    exact hsup z hz

#print axioms finiteDenjoyGreen_tendsto_zero

end Cantor.InverseSpectral.Realization.FiniteGapData
