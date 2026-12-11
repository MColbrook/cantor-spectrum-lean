module

public import Cantor.InverseSpectral.DirectCauchy.LocalGreenBounds

/-! # The actual two-pole comparison region and its full boundary

Removing two closed reference-pole disks gives a bounded open region.
Its closure stays a fixed positive distance from both poles. Every new
boundary point lies on a genuine pole circle, and the small query disk
lies inside the comparison region.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set TauCeti InnerProductSpace

def referencePoleRegion (K : Set ℝ) (hK : IsClosed K) : TopologicalSpace.Opens ℂ :=
  ⟨(denjoyBallDomain K hK 8 : Set ℂ) \ (closedBall (2*I) (1/4) ∪ closedBall (-2*I) (1/4)),
    (denjoyBallDomain K hK 8).isOpen.sdiff (isClosed_closedBall.union isClosed_closedBall)⟩

theorem closure_referencePoleRegion_subset (K : Set ℝ) (hK : IsClosed K) :
    closure (referencePoleRegion K hK : Set ℂ) ⊆
      closure (denjoyBallDomain K hK 8 : Set ℂ) ∩
        {z : ℂ | (1/4 : ℝ) ≤ dist z (2*I) ∧ (1/4 : ℝ) ≤ dist z (-2*I)} := by
  apply closure_minimal _ (isClosed_closure.inter
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))))
  intro z hz
  have hnot := not_or.mp hz.2
  exact ⟨subset_closure hz.1,⟨(not_le.mp hnot.1).le,(not_le.mp hnot.2).le⟩⟩

theorem referencePoleRegion_frontier (K : Set ℝ) (hK : IsClosed K)
    {z : ℂ} (hz : z ∈ frontier (referencePoleRegion K hK : Set ℂ)) :
    z ∈ frontier (denjoyBallDomain K hK 8 : Set ℂ) ∨
      (z ∈ denjoyBallDomain K hK 8 ∧
        (z ∈ sphere (2*I) (1/4) ∨ z ∈ sphere (-2*I) (1/4))) := by
  have hc := closure_referencePoleRegion_subset K hK (frontier_subset_closure hz)
  by_cases hΩ : z ∈ denjoyBallDomain K hK 8
  · right
    refine ⟨hΩ,?_⟩
    have hnot : z ∉ referencePoleRegion K hK :=
      ((referencePoleRegion K hK).isOpen.frontier_eq.subset hz).2
    have hb : z ∈ closedBall (2*I) (1/4) ∪ closedBall (-2*I) (1/4) :=
      by_contra (fun hn => hnot ⟨hΩ,hn⟩)
    rcases hb with hb | hb
    · exact Or.inl (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hb) hc.2.1))
    · exact Or.inr (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hb) hc.2.2))
  · left
    rw [(denjoyBallDomain K hK 8).isOpen.frontier_eq]
    exact ⟨hc.1,hΩ⟩

theorem mem_referencePoleRegion_of_small {K : Set ℝ} (hK : IsClosed K)
    {p : ℂ} (hp : p ∈ denjoyBallDomain K hK 8) (hpn : ‖p‖ ≤ (1/8 : ℝ)) :
    p ∈ referencePoleRegion K hK := by
  refine ⟨hp,?_⟩
  have hd (q : ℂ) (hq : ‖q‖=2) : (1/4 : ℝ) < dist p q := by
    have h := norm_add_le (q-p) p
    rw [sub_add_cancel,hq,norm_sub_rev,← dist_eq_norm] at h
    linarith
  exact not_or.mpr ⟨(not_le.mpr (hd (2*I) (by norm_num [norm_mul]))),
    (not_le.mpr (hd (-2*I) (by norm_num [norm_mul])))⟩

#print axioms closure_referencePoleRegion_subset
#print axioms referencePoleRegion_frontier
#print axioms mem_referencePoleRegion_of_small

end Cantor.InverseSpectral.DirectCauchy
