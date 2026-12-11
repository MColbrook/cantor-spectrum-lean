module

public import Cantor.MainAssembly.FiniteSelectionDensity
public import Cantor.InverseSpectral.HomogeneousPW.CriticalGapAllocation

/-! # Uniform actual boundary allocation from the paper's original hypotheses

Every finite selection of original complementary gaps has the constructed
critical-point boundary allocation. All constants are independent of the
selection. Its total allocated Lebesgue mass is bounded by twice the
original total gap length. Harmonic and slit-height estimates remain separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.MainAssembly

open Set MeasureTheory Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.HomogeneousPW
open scoped BigOperators ENNReal

theorem critical_allocation_total_mass_le {N : ℕ} (D : FiniteGapData N)
    (A : Fin N → Set ℝ)
    (hA : ∀j, A j⊆D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j) :
    (∑j : Fin N, volume.real (A j))≤2*(∑j : Fin N, (D.right j-D.left j)) := by
  calc
    _ ≤ ∑j : Fin N, 2*(D.right j-D.left j) := by
      apply Finset.sum_le_sum
      intro j _
      have hsub : A j⊆doubledInterval D.criticalRoot D.criticalRadius j :=
        (hA j).trans inter_subset_right
      have hf : volume (doubledInterval D.criticalRoot D.criticalRadius j)≠∞ := by
        rw [volume_doubledInterval]
        exact ENNReal.ofReal_ne_top
      have hm := measureReal_mono hsub hf
      have hre : volume.real (doubledInterval D.criticalRoot D.criticalRadius j)=4*D.criticalRadius j := by
        rw [Measure.real,volume_doubledInterval,
          ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (D.criticalRadius_pos j).le)]
      rw [hre] at hm
      linarith [D.criticalRadius_le_half_width j]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem exists_original_gap_allocation {E : Set ℝ} (hclosed : IsClosed E)
    (hmin : IsLeast E 0) (hunbounded : ¬BddAbove E) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hs : Summable (ComplementaryGap.width (E:=E))) (S : Finset (ComplementaryGap E)) :
    ∃D : FiniteGapData S.card, ∃e : Fin S.card≃S, ∃A : Fin S.card → Set ℝ,
      (∀j, D.left j=(e j).val.left) ∧ (∀j, D.right j=(e j).val.right) ∧
      (∀j, MeasurableSet (A j) ∧
        A j⊆D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j ∧
        ((min kappa 1)/2)*D.criticalRadius j/2≤volume.real (A j)) ∧
      (∀x : ℝ, (∑j : Fin S.card, (A j).indicator (fun _ => (1:ℝ)) x)≤40/((min kappa 1)/2)) ∧
      (∑j : Fin S.card, volume.real (A j))≤2*(∑'g : ComplementaryGap E, g.width) := by
  obtain ⟨D,e,hleft,hright,hbands,hDd,hbudget⟩ :=
    exists_finiteGapData_with_density hclosed hmin hunbounded hkappa hden hs S
  have hrho : 0<(min kappa 1)/2 := half_pos (lt_min hkappa (by norm_num))
  obtain ⟨A,hA,hcover⟩ := D.exists_critical_boundary_allocation hrho hDd
  refine ⟨D,e,A,hleft,hright,hA,hcover,?_⟩
  exact (critical_allocation_total_mass_le D A (fun j => (hA j).2.1)).trans
    (mul_le_mul_of_nonneg_left hbudget (by norm_num))

#print axioms critical_allocation_total_mass_le
#print axioms exists_original_gap_allocation

end Cantor.MainAssembly
