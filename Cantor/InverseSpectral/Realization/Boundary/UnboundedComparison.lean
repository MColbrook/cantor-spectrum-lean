module

public import Cantor.InverseSpectral.Realization.Boundary.Contraction

/-! # Genuine unbounded comparison from an actual zero additive tail

A continuous subharmonic function on the complement of a closed set,
nonpositive on that set and tending to zero at planar infinity, is
nonpositive everywhere. The proof uses an actual bounded ball truncation
and the canonical maximum principle. No unbounded comparison theorem is
postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set TauCeti InnerProductSpace Metric Bornology
open scoped Topology

theorem subharmonic_nonpos_of_zero_cobounded {K : Set ℂ} (hK : IsClosed K)
    {u : ℂ→ℝ} (hu : SubharmonicOn u Kᶜ) (hc : Continuous u)
    (hboundary : ∀z∈K, u z≤0) (htail : Tendsto u (cobounded ℂ) (𝓝 0)) :
    ∀z : ℂ, u z≤0 := by
  intro z
  by_cases hzK : z∈K
  · exact hboundary z hzK
  · by_contra hneg
    have hpos : 0<u z := lt_of_not_ge hneg
    let epsilon : ℝ := u z/2
    have hepsilon : 0<epsilon := half_pos hpos
    have hsmall : ∀ᶠq in cobounded ℂ, u q<epsilon :=
      (tendsto_order.mp htail).2 _ hepsilon
    obtain ⟨R,_,hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hsmall
    let S : ℝ := max R (‖z‖+1)
    let Ω : Set ℂ := ball 0 S\K
    have hΩ : IsOpen Ω := isOpen_ball.sdiff hK
    have hΩb : IsBounded Ω := isBounded_ball.subset sdiff_subset
    have hz : z∈Ω := ⟨by
      rw [mem_ball,dist_zero_right]
      exact lt_of_lt_of_le (by linarith : ‖z‖<‖z‖+1) (le_max_right _ _),hzK⟩
    have hbnd : ∀ξ∈frontier Ω, u ξ≤epsilon := by
      intro ξ hξ
      by_cases hξK : ξ∈K
      · exact (hboundary ξ hξK).trans hepsilon.le
      · have hnot : ξ∉Ω := (hΩ.frontier_eq.subset hξ).2
        have hnorm : S≤‖ξ‖ := by
          by_contra! hlt
          exact hnot ⟨by simpa only [mem_ball,dist_zero_right] using hlt,hξK⟩
        exact (hR ((le_max_left R (‖z‖+1)).trans hnorm)).le
    have hbound : u z≤epsilon :=
      (hu.mono (show Ω⊆Kᶜ from fun _ hx => hx.2)).le_of_le_frontier hΩ hΩb hc.continuousOn
        (harmonicOnNhd_const epsilon) continuousOn_const hbnd z (subset_closure hz)
    dsimp only [epsilon] at hbound
    linarith

#print axioms subharmonic_nonpos_of_zero_cobounded

end Cantor.InverseSpectral.Realization.Boundary
