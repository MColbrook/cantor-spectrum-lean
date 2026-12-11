module

public import Cantor.InverseSpectral.Realization.AbelianBandDerivative

/-! # Actual initial, intermediate and final band constants

All interval geometry is discharged from the actual finite gap ordering.
The final telescoping identity is for the literal boundary primitive.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem abelianBilinear_initial_band_constant [NeZero N] (i : ℕ) :
    (D.abelianBilinearBoundary i (D.left 0)).im=(D.abelianBilinearBoundary i 0).im := by
  apply D.abelianBilinearBoundary_im_eq_of_band i (D.left_pos 0).le
  intro x hx
  refine ⟨hx.1,fun j=>Or.inl ?_⟩
  apply hx.2.trans_le
  by_cases hj : j=0
  · simp [hj]
  · exact ((D.width_pos 0).trans (D.separated 0 j (Fin.pos_iff_ne_zero.mpr hj))).le

theorem abelianBilinear_inter_band_constant (row : ℕ) {i j : Fin N} (hij : i.val+1=j.val) :
    (D.abelianBilinearBoundary row (D.left j)).im=(D.abelianBilinearBoundary row (D.right i)).im := by
  have hijlt : i<j := by omega
  apply D.abelianBilinearBoundary_im_eq_of_band row (D.separated i j hijlt).le
  intro x hx
  refine ⟨((D.left_pos i).trans (D.width_pos i)).trans hx.1,?_⟩
  intro k
  by_cases hki : k ≤ i
  · right
    apply lt_of_le_of_lt _ hx.1
    rcases lt_or_eq_of_le hki with hlt|heq
    · exact ((D.separated k i hlt).trans (D.width_pos i)).le
    · simp [heq]
  · left
    have hjk : j ≤ k := by omega
    apply hx.2.trans_le
    rcases lt_or_eq_of_le hjk with hlt|heq
    · exact ((D.width_pos j).trans (D.separated j k hlt)).le
    · simp [heq]

theorem abelianBilinear_final_band_constant (row : ℕ) (j : Fin N) (hlast : ∀k : Fin N,k ≤ j)
    {x : ℝ} (hx : D.right j≤x) :
    (D.abelianBilinearBoundary row x).im=(D.abelianBilinearBoundary row (D.right j)).im := by
  apply D.abelianBilinearBoundary_im_eq_of_band row hx
  intro t ht
  refine ⟨((D.left_pos j).trans (D.width_pos j)).trans ht.1,fun k=>Or.inr ?_⟩
  apply lt_of_le_of_lt _ ht.1
  rcases lt_or_eq_of_le (hlast k) with hlt|heq
  · exact ((D.separated k j hlt).trans (D.width_pos j)).le
  · simp [heq]

theorem sum_consecutive_increments {n : ℕ} (A B : Fin (n+1)→ℝ)
    (hadj : ∀j : Fin n,A j.succ=B j.castSucc) :
    (∑ j : Fin (n+1), (B j - A j)) = B (Fin.last n) - A 0 := by
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp_rw [hadj]
  ring

theorem sum_abelianBilinear_gap_increments {n : ℕ} (D : FiniteGapData (n+1)) (row : ℕ) :
    (∑ j : Fin (n+1), ((D.abelianBilinearBoundary row (D.right j)).im -
      (D.abelianBilinearBoundary row (D.left j)).im)) =
        (D.abelianBilinearBoundary row (D.right (Fin.last n))).im-
          (D.abelianBilinearBoundary row (D.left 0)).im := by
  apply sum_consecutive_increments
  intro j
  exact D.abelianBilinear_inter_band_constant row (i:=j.castSucc) (j:=j.succ) rfl

#print axioms abelianBilinear_initial_band_constant
#print axioms abelianBilinear_inter_band_constant
#print axioms abelianBilinear_final_band_constant
#print axioms sum_consecutive_increments
#print axioms sum_abelianBilinear_gap_increments

end Cantor.InverseSpectral.Realization.FiniteGapData
