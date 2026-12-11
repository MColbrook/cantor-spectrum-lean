module

public import Cantor.Operators.PerronGreen
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! # Positivity of the actual Perron Green function

A genuine clipped logarithmic subsolution belongs to the actual Perron
family. Its subharmonicity is proved locally: constant near the pole and
a maximum of harmonic functions elsewhere. This proves nonnegativity at
every interior point distinct from the pole without any global boundary
regularity assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti
open scoped Topology

def clippedPoleLog (p : ℂ) (epsilon : ℝ) (z : ℂ) : ℝ :=
  Real.log (max epsilon ‖z-p‖)

theorem continuous_clippedPoleLog (p : ℂ) {epsilon : ℝ} (hepsilon : 0<epsilon) :
    Continuous (clippedPoleLog p epsilon) :=
  (continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun z=>ne_of_gt (hepsilon.trans_le (le_max_left epsilon ‖z-p‖)))

theorem clippedPoleLog_eq_max {p z : ℂ} {epsilon : ℝ} (hepsilon : 0<epsilon)
    (hz : z≠p) : clippedPoleLog p epsilon z=max (Real.log epsilon) (poleLog p z) := by
  have hn : 0<‖z-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  by_cases hle : epsilon≤‖z-p‖
  · rw [clippedPoleLog,max_eq_right hle,poleLog,max_eq_right (Real.log_le_log hepsilon hle)]
  · rw [clippedPoleLog,max_eq_left (le_of_not_ge hle),poleLog,
      max_eq_left (Real.log_le_log hn (le_of_not_ge hle))]

theorem subharmonicOn_clippedPoleLog (p : ℂ) {epsilon : ℝ} (hepsilon : 0<epsilon) :
    SubharmonicOn (clippedPoleLog p epsilon) univ := by
  apply subharmonicOn_of_locally_subharmonicOn
  intro z _
  by_cases hz : ‖z-p‖<epsilon
  · let V : Set ℂ := {w | ‖w-p‖<epsilon}
    have hV : IsOpen V := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    refine ⟨V,hV,hz,(harmonicOnNhd_const (Real.log epsilon)).subharmonicOn.congr
      (isOpen_univ.inter hV) ?_⟩
    intro w hw
    change Real.log (max epsilon ‖w-p‖)=Real.log epsilon
    rw [max_eq_left (show ‖w-p‖≤epsilon from hw.2.le)]
  · have hznp : z≠p := by
      intro heq
      subst z
      have hle : epsilon≤0 := by simpa only [sub_self,norm_zero,not_lt] using hz
      exact (not_le_of_gt hepsilon) hle
    let V : Set ℂ := {p}ᶜ
    have hV : IsOpen V := isClosed_singleton.isOpen_compl
    have hlog : HarmonicOnNhd (poleLog p) (univ∩V) := by
      intro w hw
      exact harmonicAt_log_norm_sub_of_finrank_eq_two (by simp) (show w≠p from hw.2)
    refine ⟨V,hV,hznp,((harmonicOnNhd_const (Real.log epsilon)).subharmonicOn.sup
      hlog.subharmonicOn (isOpen_univ.inter hV)).congr (isOpen_univ.inter hV) ?_⟩
    intro w hw
    exact clippedPoleLog_eq_max hepsilon (show w≠p from hw.2)

theorem clippedPoleLog_mem_perronFamily {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (p : ℂ) {epsilon : ℝ} (hepsilon : 0<epsilon) (hball : ball p epsilon⊆Ω) :
    clippedPoleLog p epsilon∈perronFamily Ω (poleLog p) := by
  rw [mem_perronFamily]
  refine ⟨(subharmonicOn_clippedPoleLog p hepsilon).mono (subset_univ Ω),
    (continuous_clippedPoleLog p hepsilon).continuousOn,?_⟩
  intro z hz
  have hn : epsilon≤‖z-p‖ := by
    by_contra hnot
    have hzball : z∈ball p epsilon := by
      simpa only [mem_ball,dist_eq_norm] using lt_of_not_ge hnot
    exact (hΩ.frontier_eq.subset hz).2 (hball hzball)
  rw [clippedPoleLog,max_eq_right hn,poleLog]

theorem perronGreen_nonneg {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p z : ℂ} (hp : p∈Ω) (hz : z∈Ω) (hzp : z≠p) : 0≤perronGreen Ω p z := by
  obtain ⟨delta,hdelta,hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  let epsilon := min delta (‖z-p‖/2)
  have hn : 0<‖z-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
  have hepsilon : 0<epsilon := lt_min hdelta (half_pos hn)
  have hballepsilon : ball p epsilon⊆Ω :=
    (ball_subset_ball (min_le_left delta (‖z-p‖/2))).trans hball
  have hsub := le_perronSolution hΩ hb (isBounded_poleLog_frontier hΩ hb hp).bddAbove
    (clippedPoleLog_mem_perronFamily hΩ p hepsilon hballepsilon) (subset_closure hz)
  have heq : clippedPoleLog p epsilon z=poleLog p z := by
    rw [clippedPoleLog,max_eq_right (show epsilon≤‖z-p‖ from
      (min_le_right delta (‖z-p‖/2)).trans (by linarith)),poleLog]
  rw [heq] at hsub
  exact sub_nonneg.mpr hsub

#print axioms continuous_clippedPoleLog
#print axioms clippedPoleLog_eq_max
#print axioms subharmonicOn_clippedPoleLog
#print axioms clippedPoleLog_mem_perronFamily
#print axioms perronGreen_nonneg

end Cantor.Operators

