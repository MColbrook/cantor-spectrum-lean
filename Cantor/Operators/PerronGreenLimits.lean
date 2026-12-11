module

public import Cantor.Operators.PerronGreenPositive
import all Mathlib.Basic.Complex.Basic

/-! # Actual Green blow-up and domain comparison -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti
open scoped Topology

theorem tendsto_poleLog_atBot (p : ℂ) :
    Tendsto (poleLog p) (𝓝[≠] p) atBot := by
  have hn : Tendsto (fun z : ℂ=>‖z-p‖) (𝓝[≠] p) (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [id_eq,sub_self,norm_zero] using
        (((continuousAt_id.sub_const p).norm : ContinuousAt (fun z : ℂ=>‖z-p‖) p).mono_left (show 𝓝[≠] p≤𝓝 p from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  exact Real.tendsto_log_nhdsNE_zero.comp hn

theorem tendsto_perronGreen_atTop {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p : ℂ} (hp : p∈Ω) : Tendsto (perronGreen Ω p) (𝓝[≠] p) atTop := by
  have hP := (harmonicOnNhd_perronPoleLog hΩ hb hp p hp).1.continuousAt.tendsto.mono_left
    (show 𝓝[≠] p≤𝓝 p from nhdsWithin_le_nhds)
  have hlog := tendsto_poleLog_atBot p
  apply Filter.tendsto_atTop.mpr
  intro R
  filter_upwards [hP.eventually_const_lt
      (by linarith : perronSolution Ω (poleLog p) p-1<perronSolution Ω (poleLog p) p),
    hlog.eventually (eventually_lt_atBot (perronSolution Ω (poleLog p) p-1-R))] with z hzP hzlog
  change R≤perronSolution Ω (poleLog p) z-poleLog p z
  linarith

/-- The nonnegative comparison extends to the actual closure values. No
continuity at an irregular boundary point is inferred from this fact. -/
theorem perronGreen_nonneg_of_mem_closure {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p z : ℂ} (hp : p∈Ω) (hz : z∈closure Ω) (hzp : z≠p) : 0≤perronGreen Ω p z := by
  obtain ⟨delta,hdelta,hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  let epsilon := min delta (‖z-p‖/2)
  have hn : 0<‖z-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
  have hepsilon : 0<epsilon := lt_min hdelta (half_pos hn)
  have hballepsilon : ball p epsilon⊆Ω :=
    (ball_subset_ball (min_le_left delta (‖z-p‖/2))).trans hball
  have hsub := le_perronSolution hΩ hb (isBounded_poleLog_frontier hΩ hb hp).bddAbove
    (clippedPoleLog_mem_perronFamily hΩ p hepsilon hballepsilon) hz
  have heq : clippedPoleLog p epsilon z=poleLog p z := by
    rw [clippedPoleLog,max_eq_right (show epsilon≤‖z-p‖ from
      (min_le_right delta (‖z-p‖/2)).trans (by linarith)),poleLog]
  rw [heq] at hsub
  exact sub_nonneg.mpr hsub

/-- Actual Green functions increase with the domain. Only the larger
boundary's proved barriers are required to make its correction continuous
on the full source closure, as needed by the genuine comparison principle. -/
theorem perronGreen_mono {Ω Ω' : Set ℂ}
    (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hΩ' : IsOpen Ω') (hb' : IsBounded Ω')
    (hsub : Ω⊆Ω') (hreg : ∀ ξ∈frontier Ω', ∃ w : ℂ→ℝ, IsBarrier Ω' ξ w)
    {p : ℂ} (hp : p∈Ω) {z : ℂ} (hz : z∈closure Ω) :
    perronGreen Ω p z≤perronGreen Ω' p z := by
  have hp' : p∈Ω' := hsub hp
  have hP' : HarmonicOnNhd (perronSolution Ω' (poleLog p)) Ω :=
    (harmonicOnNhd_perronPoleLog hΩ' hb' hp').mono hsub
  have hc' : ContinuousOn (perronSolution Ω' (poleLog p)) (closure Ω) :=
    (continuousOn_perronSolution hΩ' hb' hreg
      (continuousOn_poleLog_frontier hΩ' hp')).mono (closure_mono hsub)
  have hfr : ∀ ξ∈frontier Ω, poleLog p ξ≤perronSolution Ω' (poleLog p) ξ := by
    intro ξ hξ
    have hξp : ξ≠p := by
      intro heq
      subst ξ
      exact (hΩ.frontier_eq.subset hξ).2 hp
    exact sub_nonneg.mp (perronGreen_nonneg_of_mem_closure hΩ' hb' hp'
      ((closure_mono hsub) (frontier_subset_closure hξ)) hξp)
  have hne := perronFamily_nonempty (isBounded_poleLog_frontier hΩ hb hp).bddBelow
  have hle : perronSolution Ω (poleLog p) z≤perronSolution Ω' (poleLog p) z := by
    apply perronSolution_le_of_forall_le hne
    intro v hv
    have hv' := mem_perronFamily.mp hv
    exact hv'.1.le_of_le_frontier hΩ hb hv'.2.1 hP' hc'
      (fun ξ hξ=>(hv'.2.2 ξ hξ).trans (hfr ξ hξ)) z hz
  exact sub_le_sub_right hle _

#print axioms tendsto_poleLog_atBot
#print axioms tendsto_perronGreen_atTop
#print axioms perronGreen_nonneg_of_mem_closure
#print axioms perronGreen_mono

end Cantor.Operators




