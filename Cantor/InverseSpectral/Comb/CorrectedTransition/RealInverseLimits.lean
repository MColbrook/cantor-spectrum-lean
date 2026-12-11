module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.RealInverse
public import Cantor.InverseSpectral.Comb.MonotoneInverseEndpoints

/-! # Actual one-sided inverse limits at the retained slit bases

The exact physical fibers and proved monotone inverse-endpoint theorem
give left and right limits at every actual slit base. Away from the
bases the fiber is a singleton, and the same theorem yields genuine
continuity of the chosen real inverse.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (G : FiniteGapData N)

theorem tendsto_realBoundaryInverse_left (j : Fin N) :
    Tendsto G.realBoundaryInverse (𝓝[<] G.finiteSlitBase j) (𝓝 (G.left j)) := by
  apply tendsto_right_inverse_at_plateau_left G.monotone_finiteExtension_real_boundary
    (G.width_pos j).le (G.finiteExtension_real_fiber j)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (G.finiteSlitBase_pos j))] with v hv
  exact G.finiteExtension_re_realBoundaryInverse hv.le

theorem tendsto_realBoundaryInverse_right (j : Fin N) :
    Tendsto G.realBoundaryInverse (𝓝[>] G.finiteSlitBase j) (𝓝 (G.right j)) := by
  apply tendsto_right_inverse_at_plateau_right G.monotone_finiteExtension_real_boundary
    (G.width_pos j).le (G.finiteExtension_real_fiber j)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (G.finiteSlitBase_pos j))] with v hv
  exact G.finiteExtension_re_realBoundaryInverse hv.le

theorem finiteExtension_re_fiber_ordinary {u : ℝ} (hu : 0 < u)
    (hnot : ∀ j, u ≠ G.finiteSlitBase j) (x : ℝ) :
    (G.finiteQuasimomentumExtension (x:ℂ)).re = u ↔
      x ∈ Icc (G.realBoundaryInverse u) (G.realBoundaryInverse u) := by
  have hFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  constructor
  · intro hx
    have him : (G.finiteQuasimomentumExtension (x:ℂ)).im = 0 := by
      have hB := G.finiteCombData.real_boundary_mem_frontier G.continuousOn_finiteQuasimomentumExtension
        hFd G.finiteQuasimomentumExtension_bijOn x
      rcases hB with (h | h) | h
      · exact h.2
      · exact False.elim (hu.ne' (hx.symm.trans h.1))
      · obtain ⟨_,j,hj,_⟩ := h
        exact False.elim (hnot j (hx.symm.trans hj))
    have hFx : G.finiteQuasimomentumExtension (x:ℂ) = (u:ℂ) := Complex.ext hx him
    have heq : x = G.realBoundaryInverse u :=
      G.finiteCombData.ordinary_real_fiber_subsingleton G.continuousOn_finiteQuasimomentumExtension
        hFd G.finiteQuasimomentumExtension_bijOn G.monotone_finiteExtension_real_boundary hu hnot
        hFx (G.finiteExtension_realBoundaryInverse hu.le)
    exact heq ▸ ⟨le_rfl,le_rfl⟩
  · intro hx
    have heq : x = G.realBoundaryInverse u := le_antisymm hx.2 hx.1
    rw [heq]
    exact G.finiteExtension_re_realBoundaryInverse hu.le

theorem continuousAt_realBoundaryInverse {u : ℝ} (hu : 0 < u)
    (hnot : ∀ j, u ≠ G.finiteSlitBase j) : ContinuousAt G.realBoundaryInverse u := by
  apply continuousAt_iff_continuous_left'_right'.mpr
  constructor
  · apply tendsto_right_inverse_at_plateau_left G.monotone_finiteExtension_real_boundary
      le_rfl (G.finiteExtension_re_fiber_ordinary hu hnot)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu)] with v hv
    exact G.finiteExtension_re_realBoundaryInverse hv.le
  · apply tendsto_right_inverse_at_plateau_right G.monotone_finiteExtension_real_boundary
      le_rfl (G.finiteExtension_re_fiber_ordinary hu hnot)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu)] with v hv
    exact G.finiteExtension_re_realBoundaryInverse hv.le

theorem tendsto_realBoundaryInverse_zero_right :
    Tendsto G.realBoundaryInverse (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hpos := (G.finiteCombData.real_boundary_axes G.continuousOn_finiteQuasimomentumExtension hFd
    G.finiteQuasimomentumExtension_bijOn G.finiteQuasimomentumExtension_zero
    G.tendsto_finiteExtension_cobounded_closed).2 epsilon hepsilon
  filter_upwards [Ioo_mem_nhdsGT hpos] with v hv
  have hqpos := G.realBoundaryInverse_pos hv.1
  have hqbound : G.realBoundaryInverse v < epsilon := by
    by_contra hn
    have h := G.monotone_finiteExtension_real_boundary (le_of_not_gt hn)
    change (G.finiteQuasimomentumExtension (epsilon:ℂ)).re ≤
      (G.finiteQuasimomentumExtension (G.realBoundaryInverse v:ℂ)).re at h
    rw [G.finiteExtension_re_realBoundaryInverse hv.1.le] at h
    exact hv.2.not_ge h
  simpa only [Real.dist_eq,sub_zero,abs_of_pos hqpos] using hqbound

#print axioms tendsto_realBoundaryInverse_left
#print axioms tendsto_realBoundaryInverse_right
#print axioms finiteExtension_re_fiber_ordinary
#print axioms continuousAt_realBoundaryInverse
#print axioms tendsto_realBoundaryInverse_zero_right

end Cantor.InverseSpectral.Realization.FiniteGapData
