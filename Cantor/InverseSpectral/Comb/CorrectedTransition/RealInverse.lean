module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.PhysicalFibers

/-! # A genuine real right inverse of the finite spectral boundary coordinate

Every nonnegative real target point has an actual boundary preimage.
Choosing one gives a strictly increasing right inverse in the target
coordinate; the choice at a slit base may lie anywhere in its compact
fiber. Away from the bases it is unique and equals the actual inverse
limit from the interior comb.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (G : FiniteGapData N)

def realBoundaryInverse (u : ℝ) : ℝ :=
  if hu : 0 < u then Classical.choose
    (G.finiteCombData.exists_real_boundary_preimage G.continuousOn_finiteQuasimomentumExtension
      G.finiteQuasimomentumExtension_bijOn G.tendsto_finiteExtension_cobounded_closed
      (w := (u:ℂ)) (Or.inl (Or.inl ⟨hu.le,rfl⟩))) else 0

theorem finiteExtension_realBoundaryInverse {u : ℝ} (hu : 0 ≤ u) :
    G.finiteQuasimomentumExtension (G.realBoundaryInverse u:ℂ) = (u:ℂ) := by
  by_cases hup : 0 < u
  · rw [realBoundaryInverse,dif_pos hup]
    exact Classical.choose_spec
      (G.finiteCombData.exists_real_boundary_preimage G.continuousOn_finiteQuasimomentumExtension
        G.finiteQuasimomentumExtension_bijOn G.tendsto_finiteExtension_cobounded_closed
        (w := (u:ℂ)) (Or.inl (Or.inl ⟨hup.le,rfl⟩)))
  · have hu0 : u = 0 := le_antisymm (le_of_not_gt hup) hu
    simp [realBoundaryInverse,hu0]

theorem finiteExtension_re_realBoundaryInverse {u : ℝ} (hu : 0 ≤ u) :
    (G.finiteQuasimomentumExtension (G.realBoundaryInverse u:ℂ)).re = u := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (G.finiteExtension_realBoundaryInverse hu)

@[simp] theorem realBoundaryInverse_zero : G.realBoundaryInverse 0 = 0 := by
  simp [realBoundaryInverse]

theorem realBoundaryInverse_pos {u : ℝ} (hu : 0 < u) : 0 < G.realBoundaryInverse u := by
  by_contra hn
  have h := G.monotone_finiteExtension_real_boundary (le_of_not_gt hn)
  change (G.finiteQuasimomentumExtension (G.realBoundaryInverse u:ℂ)).re ≤
    (G.finiteQuasimomentumExtension (0:ℂ)).re at h
  rw [G.finiteExtension_re_realBoundaryInverse hu.le,G.finiteQuasimomentumExtension_zero,
    Complex.zero_re] at h
  exact hu.not_ge h

theorem strictMonoOn_realBoundaryInverse : StrictMonoOn G.realBoundaryInverse (Ici 0) := by
  intro u hu v hv huv
  by_contra hn
  have h := G.monotone_finiteExtension_real_boundary (le_of_not_gt hn)
  change (G.finiteQuasimomentumExtension (G.realBoundaryInverse v:ℂ)).re ≤
    (G.finiteQuasimomentumExtension (G.realBoundaryInverse u:ℂ)).re at h
  rw [G.finiteExtension_re_realBoundaryInverse hv,G.finiteExtension_re_realBoundaryInverse hu] at h
  exact huv.not_ge h

theorem tendsto_inverse_ordinary_real {u : ℝ} (hu : 0 < u)
    (hnot : ∀ j, u ≠ G.finiteSlitBase j) :
    Tendsto (invFunOn G.finiteQuasimomentumExtension upperHalfPlaneSet)
      (𝓝[G.finiteCombData.domain] (u:ℂ)) (𝓝 (G.realBoundaryInverse u:ℂ)) := by
  have hFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  obtain ⟨q,hqpos,hq,hlim⟩ := G.finiteCombData.exists_ordinary_inverse_boundary
    G.continuousOn_finiteQuasimomentumExtension hFd G.finiteQuasimomentumExtension_bijOn
    G.finiteQuasimomentumExtension_zero G.tendsto_finiteExtension_cobounded_closed
    G.monotone_finiteExtension_real_boundary hu hnot
  have heq : q = G.realBoundaryInverse u :=
    G.finiteCombData.ordinary_real_fiber_subsingleton G.continuousOn_finiteQuasimomentumExtension
      hFd G.finiteQuasimomentumExtension_bijOn G.monotone_finiteExtension_real_boundary hu hnot
      hq (G.finiteExtension_realBoundaryInverse hu.le)
  simpa only [heq] using hlim

#print axioms finiteExtension_realBoundaryInverse
#print axioms finiteExtension_re_realBoundaryInverse
#print axioms realBoundaryInverse_zero
#print axioms realBoundaryInverse_pos
#print axioms strictMonoOn_realBoundaryInverse
#print axioms tendsto_inverse_ordinary_real

end Cantor.InverseSpectral.Realization.FiniteGapData
