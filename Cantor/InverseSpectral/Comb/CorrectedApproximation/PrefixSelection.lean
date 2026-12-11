module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.RetainedBudget

/-! # Constructed increasing selections of the same original physical gaps

Finite original prefixes may use different sorted index permutations.
The actual shared endpoints identify the retained indices and prove that
they are increasing. Thus finite corrected-spectrum existence and its
full budget apply to the actual original prefix labels, without assuming
an index-order compatibility oracle.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped BigOperators

def retainedPrefixIndex (labels : ∀ n : ℕ, Fin n ≃ Fin n) {N M : ℕ} (hNM : N ≤ M)
    (j : Fin N) : Fin M :=
  labels M ⟨((labels N).symm j).val,((labels N).symm j).isLt.trans_le hNM⟩

theorem finiteGap_left_strictMono {N : ℕ} (D : FiniteGapData N) : StrictMono D.left := by
  intro i j hij
  exact (D.width_pos i).trans (D.separated i j hij)

theorem retainedPrefixIndex_left (D : ∀ n, FiniteGapData n)
    (labels : ∀ n : ℕ, Fin n ≃ Fin n) (a : ℕ → ℝ)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = a j.val)
    {N M : ℕ} (hNM : N ≤ M) (j : Fin N) :
    (D M).left (retainedPrefixIndex labels hNM j) = (D N).left j := by
  rw [retainedPrefixIndex,ha]
  simpa only [Equiv.apply_symm_apply] using (ha N ((labels N).symm j)).symm

theorem retainedPrefixIndex_right (D : ∀ n, FiniteGapData n)
    (labels : ∀ n : ℕ, Fin n ≃ Fin n) (b : ℕ → ℝ)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = b j.val)
    {N M : ℕ} (hNM : N ≤ M) (j : Fin N) :
    (D M).right (retainedPrefixIndex labels hNM j) = (D N).right j := by
  rw [retainedPrefixIndex,hb]
  simpa only [Equiv.apply_symm_apply] using (hb N ((labels N).symm j)).symm

theorem retainedPrefixIndex_strictMono (D : ∀ n, FiniteGapData n)
    (labels : ∀ n : ℕ, Fin n ≃ Fin n) (a : ℕ → ℝ)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = a j.val)
    {N M : ℕ} (hNM : N ≤ M) : StrictMono (retainedPrefixIndex labels hNM) := by
  intro i j hij
  have hleft : (D M).left (retainedPrefixIndex labels hNM i) <
      (D M).left (retainedPrefixIndex labels hNM j) := by
    rw [retainedPrefixIndex_left D labels a ha,retainedPrefixIndex_left D labels a ha]
    exact finiteGap_left_strictMono (D N) hij
  by_contra hn
  exact hleft.not_ge ((finiteGap_left_strictMono (D M)).monotone (le_of_not_gt hn))

theorem exists_actual_budgeted_corrected_prefix (D : ∀ n, FiniteGapData n)
    (labels : ∀ n : ℕ, Fin n ≃ Fin n) (a : ℕ → ℝ)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = a j.val)
    {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j-(D n).left j)) ≤ G)
    {N M : ℕ} (hNM : N ≤ M) :
    ∃ K : FiniteGapData N,
      (∀ j, K.finiteSlitBase j = (D M).finiteSlitBase (retainedPrefixIndex labels hNM j)) ∧
      (∀ j, K.finiteSlitHeight j = (D M).finiteSlitHeight (retainedPrefixIndex labels hNM j)) ∧
      (∑ j : Fin N, (K.right j-K.left j)) ≤ G := by
  obtain ⟨K,hbase,hheight,hKU,hbudget⟩ := exists_actual_retained_gap_budget (D M)
    (retainedPrefixIndex labels hNM) (retainedPrefixIndex_strictMono D labels a ha hNM)
  exact ⟨K,hbase,hheight,hbudget.trans (hG M)⟩

#print axioms retainedPrefixIndex
#print axioms finiteGap_left_strictMono
#print axioms retainedPrefixIndex_left
#print axioms retainedPrefixIndex_right
#print axioms retainedPrefixIndex_strictMono
#print axioms exists_actual_budgeted_corrected_prefix

end Cantor.InverseSpectral.Comb
