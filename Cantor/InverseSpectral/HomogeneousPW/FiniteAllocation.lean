module

public import Cantor.InverseSpectral.HomogeneousPW.LocalMultiplicityPacking

/-! # Constructed boundary subsets with uniform mass and overlap

This completes the actual finite measure allocation in Jones--Marshall,
Lemma 3.2, from disjoint inner intervals and local boundary density.
All multiplicity-integral premises of the abstract cutoff lemma are proved.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory
open scoped BigOperators ENNReal

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem exists_boundary_allocation (c r : J → ℝ) (hr : ∀j, 0<r j)
    (hd : Pairwise (fun i j => Disjoint
      (Ioo (c i-r i) (c i+r i)) (Ioo (c j-r j) (c j+r j))))
    (E : Set ℝ) (hE : MeasurableSet E) {kappa : ℝ} (hkappa : 0<kappa)
    (hmass : ∀j, kappa*r j≤volume.real (E∩doubledInterval c r j)) :
    ∃A : J → Set ℝ,
      (∀j, MeasurableSet (A j) ∧ A j⊆E∩doubledInterval c r j ∧
        kappa*r j/2≤volume.real (A j)) ∧
      (∀x : ℝ, (∑j : J, (A j).indicator (fun _ => (1:ℝ)) x)≤40/kappa) := by
  let U := doubledInterval c r
  have hU (j : J) : MeasurableSet (U j) := measurableSet_Ioo
  have hf (j : J) : volume (U j)≠∞ := by rw [volume_doubledInterval]; exact ENNReal.ofReal_ne_top
  refine ⟨allocatedBoundary E r U (40/kappa),?_,?_⟩
  · exact allocatedBoundary_large_mass E hE r U hU hf hkappa hr hmass
      (integrableOn_localMultiplicity r U hU hf)
      (integral_localMultiplicity_le_twenty c r hr hd)
  · exact allocatedBoundary_overlap E r U (div_pos (by norm_num) hkappa)

#print axioms exists_boundary_allocation

end Cantor.InverseSpectral.HomogeneousPW
