module

public import Cantor.InverseSpectral.Realization.CriticalRootCompactness
public import Cantor.MainAssembly.GapSelections
public import Mathlib.Basic.Denumerable

/-! # Constructed labelled finite exhaustion of the original infinite gaps

The actual complementary gaps are countable. In the infinite case a plain
enumeration is chosen, and each finite prefix is sorted spatially into the
genuine finite-gap construction. A separate permutation preserves every
original label. This does not impose an increasing enumeration on a Cantor
gap family. Critical-root subsequences are then genuinely constructed.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Filter Set MeasureTheory Cantor.MainAssembly
open scoped Topology

theorem exists_labeled_gap_prefix {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
    (hmin : IsLeast E 0) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) (n : ℕ) :
    ∃D : FiniteGapData n, ∃labels : Fin n≃Fin n,
      (∀j : Fin n, D.left (labels j)=(enum j.val).left) ∧
      (∀j : Fin n, D.right (labels j)=(enum j.val).right) := by
  classical
  let S : Finset (ComplementaryGap E) := (Finset.range n).image enum
  have hcard : S.card=n := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ enum.injective,Finset.card_range]
  obtain ⟨D,e,hleft,hright⟩ : ∃D : FiniteGapData n, ∃e : Fin n≃S,
      (∀i, D.left i=(e i).val.left) ∧ (∀i, D.right i=(e i).val.right) := by
    have hex := ComplementaryGap.exists_finiteGapData hmin hkappa hden S
    rw [hcard] at hex
    exact hex
  let original : Fin n≃S :=
    { toFun := fun j => ⟨enum j.val,Finset.mem_image.mpr
        ⟨j.val,Finset.mem_range.mpr j.isLt,rfl⟩⟩
      invFun := fun g => ⟨enum.symm g.val,by
        obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp g.property
        have heq : enum.symm g.val=j := by rw [← hje,enum.symm_apply_apply]
        rw [heq]
        exact Finset.mem_range.mp hj⟩
      left_inv := fun j => by apply Fin.ext; exact enum.symm_apply_apply j.val
      right_inv := fun g => Subtype.ext (enum.apply_symm_apply g.val) }
  refine ⟨D,original.trans e.symm,?_,?_⟩
  · intro j
    rw [hleft]
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  · intro j
    rw [hright]
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl

theorem exists_actual_gap_critical_subsequence {E : Set ℝ} [Infinite (ComplementaryGap E)]
    (hmin : IsLeast E 0) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    ∃enum : ℕ≃ComplementaryGap E, ∃D : ∀n, FiniteGapData n,
      ∃labels : ∀n, Fin n≃Fin n,
      (∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left) ∧
      (∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right) ∧
      ∃c : ℕ→ℝ, (∀j, c j∈Icc (enum j).left (enum j).right) ∧
        ∃s : ℕ→ℕ, StrictMono s ∧ ∀j,
          Tendsto (fun n => extendedCriticalRoot D labels (fun i => (enum i).left) (s n) j)
            atTop (𝓝 (c j)) := by
  classical
  let enum : ℕ≃ComplementaryGap E := Classical.choice inferInstance
  choose D labels hleft hright using exists_labeled_gap_prefix enum hmin hkappa hden
  obtain ⟨c,hc,s,hs,hlim⟩ := exists_criticalRoot_subsequence D labels
    (fun j => (enum j).left) (fun j => (enum j).right)
    (fun j => (enum j).left_lt_right.le) hleft hright
  exact ⟨enum,D,labels,hleft,hright,c,hc,s,hs,hlim⟩

#print axioms exists_labeled_gap_prefix
#print axioms exists_actual_gap_critical_subsequence

end Cantor.InverseSpectral.Realization
