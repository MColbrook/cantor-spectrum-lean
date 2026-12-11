module

public import Cantor.InverseSpectral.HomogeneousPW.DenjoyPerron
public import TauCeti.Analysis.Complex.ReImTopology

/-! # The actual bounded Denjoy domain is dense in its containing ball -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem closure_boundedDenjoyDomain {R : ℝ} (hR : 0<R) :
    closure (D.boundedDenjoyDomain R)=closedBall (0:ℂ) R := by
  apply le_antisymm
  · exact (closure_mono sdiff_subset).trans closure_ball_subset_closedBall
  · have hd : ball (0:ℂ) R⊆closure (D.boundedDenjoyDomain R) := by
      apply (Complex.dense_setOf_im_ne_zero.open_subset_closure_inter isOpen_ball).trans
      apply closure_mono
      intro z hz
      exact ⟨hz.1,fun h=>hz.2 h.1⟩
    rw [←closure_ball (0:ℂ) hR.ne']
    exact closure_minimal hd isClosed_closure

theorem sphere_mem_frontier_boundedDenjoyDomain {R : ℝ} (hR : 0<R) {z : ℂ}
    (hz : z∈sphere (0:ℂ) R) : z∈frontier (D.boundedDenjoyDomain R) := by
  rw [(D.isOpen_boundedDenjoyDomain R).frontier_eq,D.closure_boundedDenjoyDomain hR]
  exact ⟨sphere_subset_closedBall hz,fun h=>not_lt_of_ge (mem_sphere.mp hz).ge (mem_ball.mp h.1)⟩

#print axioms closure_boundedDenjoyDomain
#print axioms sphere_mem_frontier_boundedDenjoyDomain

end Cantor.InverseSpectral.Realization.FiniteGapData
