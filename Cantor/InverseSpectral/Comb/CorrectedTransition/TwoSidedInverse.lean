module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.RealInverseLimits

/-! # The two actual endpoint values of the real finite-comb inverse

At a slit base the left approach has the lower physical endpoint and
the right approach has the upper endpoint. At ordinary values both
approaches equal the unique real inverse. The boundary origin has
right limit zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Filter
open scoped Topology

variable {N : ℕ} (G : FiniteGapData N)

def leftBoundaryInverse (u : ℝ) : ℝ :=
  if h : ∃ j, G.finiteSlitBase j = u then G.left (Classical.choose h) else G.realBoundaryInverse u

def rightBoundaryInverse (u : ℝ) : ℝ :=
  if h : ∃ j, G.finiteSlitBase j = u then G.right (Classical.choose h) else G.realBoundaryInverse u

theorem leftBoundaryInverse_at_base (j : Fin N) : G.leftBoundaryInverse (G.finiteSlitBase j) = G.left j := by
  have h : ∃ k, G.finiteSlitBase k = G.finiteSlitBase j := ⟨j,rfl⟩
  rw [leftBoundaryInverse,dif_pos h]
  have hk : Classical.choose h = j := G.finiteSlitBase_strictMono.injective (Classical.choose_spec h)
  rw [hk]

theorem rightBoundaryInverse_at_base (j : Fin N) : G.rightBoundaryInverse (G.finiteSlitBase j) = G.right j := by
  have h : ∃ k, G.finiteSlitBase k = G.finiteSlitBase j := ⟨j,rfl⟩
  rw [rightBoundaryInverse,dif_pos h]
  have hk : Classical.choose h = j := G.finiteSlitBase_strictMono.injective (Classical.choose_spec h)
  rw [hk]

theorem boundaryInverse_eq_ordinary {u : ℝ} (hnot : ∀ j, u ≠ G.finiteSlitBase j) :
    G.leftBoundaryInverse u = G.realBoundaryInverse u ∧
      G.rightBoundaryInverse u = G.realBoundaryInverse u := by
  have hnone : ¬ ∃ j, G.finiteSlitBase j = u := by
    rintro ⟨j,hj⟩
    exact hnot j hj.symm
  simp only [leftBoundaryInverse,rightBoundaryInverse,dif_neg hnone,and_self]

@[simp] theorem rightBoundaryInverse_zero : G.rightBoundaryInverse 0 = 0 := by
  rw [(G.boundaryInverse_eq_ordinary (fun j => (G.finiteSlitBase_pos j).ne)).2,G.realBoundaryInverse_zero]

theorem tendsto_realInverse_left_value {u : ℝ} (hu : 0 < u) :
    Tendsto G.realBoundaryInverse (𝓝[<] u) (𝓝 (G.leftBoundaryInverse u)) := by
  by_cases hex : ∃ j, G.finiteSlitBase j = u
  · obtain ⟨j,rfl⟩ := hex
    rw [G.leftBoundaryInverse_at_base]
    exact G.tendsto_realBoundaryInverse_left j
  · have hnot : ∀ j, u ≠ G.finiteSlitBase j := fun j hj => hex ⟨j,hj.symm⟩
    rw [(G.boundaryInverse_eq_ordinary hnot).1]
    exact (G.continuousAt_realBoundaryInverse hu hnot).tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_realInverse_right_value {u : ℝ} (hu : 0 ≤ u) :
    Tendsto G.realBoundaryInverse (𝓝[>] u) (𝓝 (G.rightBoundaryInverse u)) := by
  by_cases hu0 : u = 0
  · subst u
    rw [G.rightBoundaryInverse_zero]
    exact G.tendsto_realBoundaryInverse_zero_right
  have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  by_cases hex : ∃ j, G.finiteSlitBase j = u
  · obtain ⟨j,rfl⟩ := hex
    rw [G.rightBoundaryInverse_at_base]
    exact G.tendsto_realBoundaryInverse_right j
  · have hnot : ∀ j, u ≠ G.finiteSlitBase j := fun j hj => hex ⟨j,hj.symm⟩
    rw [(G.boundaryInverse_eq_ordinary hnot).2]
    exact (G.continuousAt_realBoundaryInverse hup hnot).tendsto.mono_left nhdsWithin_le_nhds

#print axioms leftBoundaryInverse_at_base
#print axioms rightBoundaryInverse_at_base
#print axioms boundaryInverse_eq_ordinary
#print axioms rightBoundaryInverse_zero
#print axioms tendsto_realInverse_left_value
#print axioms tendsto_realInverse_right_value

end Cantor.InverseSpectral.Realization.FiniteGapData
