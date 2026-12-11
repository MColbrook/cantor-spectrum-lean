module

public import Cantor.InverseSpectral.HomogeneousPW.CriticalGapAllocation
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! # The actual allocated boundary has finite frontier

Outside the finitely many original interval endpoints all memberships in
the cutoff are locally constant. Thus the allocated set agrees almost
everywhere with its open interior. This justifies continuous test functions
from below for the actual allocation, without making that claim for an
arbitrary measurable boundary set.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Filter
open scoped Topology BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem eventually_membership_iff_of_notMem_frontier {E : Set ℝ} {x : ℝ}
    (hx : x∉frontier E) : ∀ᶠy in 𝓝 x, (y∈E ↔ x∈E) := by
  by_cases hxE : x∈E
  · have hi : x∈interior E := (mem_interior_iff_notMem_frontier hxE).mpr hx
    have hmem : ∀ᶠy in 𝓝 x, y∈E := mem_interior_iff_mem_nhds.mp hi
    exact hmem.mono (fun y hy => by simp [hxE,hy])
  · have hic : x∈interior Eᶜ := (mem_interior_iff_notMem_frontier hxE).mpr (by simpa using hx)
    have hmem : ∀ᶠy in 𝓝 x, y∈Eᶜ := mem_interior_iff_mem_nhds.mp hic
    exact hmem.mono (fun y hy => ⟨fun h => False.elim (hy h),fun h => False.elim (hxE h)⟩)

theorem frontier_multiplicity_cutoff_subset (r : J → ℝ) (U : J → Set ℝ) (j : J) (L : ℝ) :
    frontier {x | localMultiplicity r U j x<L}⊆⋃k : J, frontier (U k) := by
  classical
  intro x hx
  by_contra hnone
  have hnot (k : J) : x∉frontier (U k) := fun h => hnone (mem_iUnion.mpr ⟨k,h⟩)
  have hlocal : ∀ᶠy in 𝓝 x, localMultiplicity r U j y=localMultiplicity r U j x := by
    have hall : ∀ᶠy in 𝓝 x, ∀k : J, (y∈U k ↔ x∈U k) :=
      Filter.eventually_all.mpr (fun k => eventually_membership_iff_of_notMem_frontier (hnot k))
    filter_upwards [hall] with y hy
    simp only [localMultiplicity,Set.indicator_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [hy k]
  by_cases hcut : localMultiplicity r U j x<L
  · have hi : x∈interior {y | localMultiplicity r U j y<L} :=
      mem_interior_iff_mem_nhds.mpr (hlocal.mono (fun y hy => by simpa only [hy] using hcut))
    exact hx.2 hi
  · have hi : x∈interior {y | localMultiplicity r U j y<L}ᶜ :=
      mem_interior_iff_mem_nhds.mpr (hlocal.mono (fun y hy => by simpa only [mem_compl_iff,mem_setOf_eq,hy] using hcut))
    have hxc : x∈frontier {y | localMultiplicity r U j y<L}ᶜ := by simpa only [frontier_compl] using hx
    exact hxc.2 hi

theorem finite_frontier_allocatedBoundary {E : Set ℝ} (hE : (frontier E).Finite)
    (r : J → ℝ) (U : J → Set ℝ) (hU : ∀k, (frontier (U k)).Finite) (L : ℝ) (j : J) :
    (frontier (allocatedBoundary E r U L j)).Finite := by
  have hcut : (frontier {x | localMultiplicity r U j x<L}).Finite :=
    (Set.finite_iUnion hU).subset (frontier_multiplicity_cutoff_subset r U j L)
  have hfirst : (frontier (E∩U j)).Finite :=
    (hE.union (hU j)).subset (by
      intro x hx
      rcases frontier_inter_subset E (U j) hx with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2)
  apply (hfirst.union hcut).subset
  intro x hx
  rcases frontier_inter_subset (E∩U j) {x | localMultiplicity r U j x<L} hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

theorem measure_interior_eq_of_finite_frontier {A : Set ℝ} (hA : (frontier A).Finite) :
    volume (interior A)=volume A := by
  rw [←self_sdiff_frontier A]
  exact measure_sdiff_null' (measure_mono_null inter_subset_right (hA.measure_zero volume))

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Cantor.InverseSpectral.HomogeneousPW

variable {N : ℕ} (D : FiniteGapData N)

theorem finite_frontier_finiteBands : (frontier D.finiteBands).Finite := by
  have hg (j : Fin N) : (frontier (Ioo (D.left j) (D.right j))).Finite := by
    rw [frontier_Ioo (D.width_pos j)]
    exact (Set.finite_singleton _).insert _
  have hunion : (frontier (⋃j : Fin N, Ioo (D.left j) (D.right j))).Finite := by
    apply (Set.finite_iUnion hg).subset
    simpa only [Finset.mem_univ,Set.iUnion_true] using
      Finset.frontier_biUnion_subset (Finset.univ : Finset (Fin N)) (fun j => Ioo (D.left j) (D.right j))
  have hzero : (frontier (Ici (0:ℝ))).Finite := by rw [frontier_Ici];exact Set.finite_singleton _
  apply (hzero.union hunion).subset
  intro x hx
  rcases frontier_inter_subset (Ici (0:ℝ)) (⋃j : Fin N, Ioo (D.left j) (D.right j))ᶜ hx with h | h
  · exact Or.inl h.1
  · exact Or.inr (by simpa only [frontier_compl] using h.2)

theorem finite_frontier_critical_allocatedBoundary (L : ℝ) (j : Fin N) :
    (frontier (allocatedBoundary D.finiteBands D.criticalRadius
      (doubledInterval D.criticalRoot D.criticalRadius) L j)).Finite := by
  apply finite_frontier_allocatedBoundary D.finite_frontier_finiteBands
  intro k
  rw [doubledInterval,frontier_Ioo (by linarith [D.criticalRadius_pos k])]
  exact (Set.finite_singleton _).insert _

theorem measure_interior_critical_allocatedBoundary (L : ℝ) (j : Fin N) :
    volume (interior (allocatedBoundary D.finiteBands D.criticalRadius
      (doubledInterval D.criticalRoot D.criticalRadius) L j))=
    volume (allocatedBoundary D.finiteBands D.criticalRadius
      (doubledInterval D.criticalRoot D.criticalRadius) L j) :=
  measure_interior_eq_of_finite_frontier (D.finite_frontier_critical_allocatedBoundary L j)

#print axioms Cantor.InverseSpectral.HomogeneousPW.eventually_membership_iff_of_notMem_frontier
#print axioms Cantor.InverseSpectral.HomogeneousPW.frontier_multiplicity_cutoff_subset
#print axioms Cantor.InverseSpectral.HomogeneousPW.finite_frontier_allocatedBoundary
#print axioms Cantor.InverseSpectral.HomogeneousPW.measure_interior_eq_of_finite_frontier
#print axioms finite_frontier_finiteBands
#print axioms finite_frontier_critical_allocatedBoundary
#print axioms measure_interior_critical_allocatedBoundary

end Cantor.InverseSpectral.Realization.FiniteGapData
