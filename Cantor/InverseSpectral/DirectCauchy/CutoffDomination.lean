module

public import Cantor.InverseSpectral.DirectCauchy.OuterReferenceHarnack

/-! # Genuine domination by the constructed outer cutoff potential

The source function vanishes on the carrier and is bounded on the outer
circle. The actual cutoff potential equals one there and is nonnegative
on the carrier. The bounded-domain maximum principle proves domination.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary

theorem harmonic_le_mul_cutoff_extension {K : Set ℝ} (hK : IsClosed K)
    {H u : ℂ → ℝ} (hH : HarmonicOnNhd H (denjoyBallDomain K hK 8))
    (hHc : ContinuousOn H (closedBall (0 : ℂ) 8))
    (hHb : EqOn H denjoyOuterCutoff (frontier (denjoyBallDomain K hK 8 : Set ℂ)))
    (hH0 : ∀z ∈ closedBall (0 : ℂ) 8, 0 ≤ H z)
    (hu : HarmonicOnNhd u (denjoyBallDomain K hK 8))
    (huc : ContinuousOn u (closedBall (0 : ℂ) 8))
    (hz : ∀z ∈ closedBall (0 : ℂ) 8 ∩ realCarrier K, u z=0)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀z ∈ closedBall (0 : ℂ) 8, u z ≤ M) :
    ∀p ∈ denjoyBallDomain K hK 8, u p ≤ M*H p := by
  let Ω := denjoyBallDomain K hK 8
  have hb : IsBounded (Ω : Set ℂ) := isBounded_ball.subset sdiff_subset
  have hcl : closure (Ω : Set ℂ)=closedBall (0 : ℂ) 8 :=
    closure_denjoyBallDomain K hK (by norm_num)
  have hMH : HarmonicOnNhd (fun z => M*H z) Ω := by
    have hmul : HarmonicOnNhd (M • H) Ω := hH.const_smul
    simpa only [Pi.smul_apply,smul_eq_mul] using! hmul
  have hbc : ∀ξ ∈ frontier (Ω : Set ℂ), u ξ ≤ M*H ξ := by
    intro ξ hξ
    have hξcl : ξ ∈ closedBall (0 : ℂ) 8 := hcl ▸ frontier_subset_closure hξ
    by_cases hξK : ξ ∈ realCarrier K
    · rw [hz ξ ⟨hξcl,hξK⟩]
      exact mul_nonneg hM (hH0 ξ hξcl)
    · have hnot : ξ ∉ ball (0 : ℂ) 8 :=
        fun h => (Ω.isOpen.frontier_eq.subset hξ).2 ⟨h,hξK⟩
      have hn : (8 : ℝ) ≤ ‖ξ‖ := by simpa only [mem_ball_zero_iff,not_lt] using hnot
      rw [hHb hξ,denjoyOuterCutoff_one_of_two_le (by linarith),mul_one]
      exact hbound ξ hξcl
  intro p hp
  exact hu.subharmonicOn.le_of_le_frontier Ω.isOpen hb
    (by simpa only [hcl] using huc) hMH
    (by simpa only [hcl,Pi.mul_apply] using! continuousOn_const.mul hHc) hbc p (subset_closure hp)

#print axioms harmonic_le_mul_cutoff_extension

end Cantor.InverseSpectral.DirectCauchy
