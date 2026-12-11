module

public import Cantor.InverseSpectral.InfiniteAbel.FirstKindCoordinates
public import Cantor.InverseSpectral.InfiniteAbel.FirstKindHarmonic

/-! # The genuine normalized first-kind boundary coordinates are spectral steps

The actual inverse period map has the exact Kronecker gap increments.
Combining them with the proved constant values between gaps identifies
its literal boundary values on the entire finite-band carrier: zero to
the left of the chosen gap and one to its right.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem firstKindNormalizedBoundary_eq_of_band (k : Fin N) {p q : ℝ} (hpq : p≤q)
    (hside : ∀x∈Ioo p q,0<x ∧ ∀j : Fin N,x<D.left j ∨ D.right j<x) :
    D.firstKindNormalizedBoundary k q=D.firstKindNormalizedBoundary k p := by
  have hv : D.firstKindImaginaryVector q=D.firstKindImaginaryVector p := by
    funext i
    exact D.firstKindBoundary_im_eq_of_band i.val hpq hside
  simp only [firstKindNormalizedBoundary,hv]

theorem firstKindNormalized_initial_band (k : Fin N) [NeZero N] :
    D.firstKindNormalizedBoundary k (D.left 0)=0 := by
  rw [←D.firstKindNormalizedBoundary_zero k]
  apply D.firstKindNormalizedBoundary_eq_of_band k (D.left_pos 0).le
  intro x hx
  refine ⟨hx.1,fun j=>Or.inl ?_⟩
  apply hx.2.trans_le
  by_cases hj : j=0
  · simp [hj]
  · exact ((D.width_pos 0).trans (D.separated 0 j (Fin.pos_iff_ne_zero.mpr hj))).le

theorem firstKindNormalized_inter_band (k : Fin N) {i j : Fin N} (hij : i.val+1=j.val) :
    D.firstKindNormalizedBoundary k (D.left j)=D.firstKindNormalizedBoundary k (D.right i) := by
  have hijlt : i<j := by omega
  apply D.firstKindNormalizedBoundary_eq_of_band k (D.separated i j hijlt).le
  intro x hx
  refine ⟨((D.left_pos i).trans (D.width_pos i)).trans hx.1,?_⟩
  intro l
  by_cases hli : l ≤ i
  · right
    apply lt_of_le_of_lt _ hx.1
    rcases lt_or_eq_of_le hli with hlt|heq
    · exact ((D.separated l i hlt).trans (D.width_pos i)).le
    · simp [heq]
  · left
    have hjl : j≤l := by omega
    apply hx.2.trans_le
    rcases lt_or_eq_of_le hjl with hlt|heq
    · exact ((D.width_pos j).trans (D.separated j l hlt)).le
    · simp [heq]

theorem firstKindNormalized_left_value (k j : Fin N) :
    D.firstKindNormalizedBoundary k (D.left j)=if k<j then (1:ℝ) else 0 := by
  classical
  letI : NeZero N := ⟨by have hk:=k.isLt;omega⟩
  have haux : ∀m : ℕ,∀j : Fin N,j.val=m →
      D.firstKindNormalizedBoundary k (D.left j)=if k<j then (1:ℝ) else 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj0 : j=0 := Fin.ext hj
      subst j
      simpa using D.firstKindNormalized_initial_band k
    | succ m ih =>
      intro j hj
      let i : Fin N := ⟨m,by omega⟩
      have hi : i.val=m := rfl
      have hiprev := ih i rfl
      have hinter := D.firstKindNormalized_inter_band k (i:=i) (j:=j) (by omega)
      have hinc := D.firstKindNormalizedBoundary_gap_increment k i
      have hij : i<j := by omega
      by_cases hki : k=i
      · subst k
        simp only [lt_self_iff_false,ite_false] at hiprev
        simp at hinc
        rw [ite_eq_left hij]
        linarith
      · simp only [ite_eq_right hki] at hinc
        by_cases hklt : k < i
        · rw [ite_eq_left hklt] at hiprev
          rw [ite_eq_left (hklt.trans hij)]
          linarith
        · have hnot : ¬k<j := by omega
          rw [ite_eq_right hklt] at hiprev
          rw [ite_eq_right hnot]
          linarith
  exact haux j.val j rfl

theorem firstKindNormalized_right_value (k j : Fin N) :
    D.firstKindNormalizedBoundary k (D.right j)=if k≤j then (1:ℝ) else 0 := by
  classical
  have hleft := D.firstKindNormalized_left_value k j
  have hinc := D.firstKindNormalizedBoundary_gap_increment k j
  by_cases hk : k=j
  · subst k
    simp only [lt_self_iff_false,ite_false] at hleft
    simp at hinc
    simp only [le_refl,ite_true]
    linarith
  · simp only [ite_eq_right hk] at hinc
    by_cases hlt : k<j
    · rw [ite_eq_left hlt] at hleft
      rw [ite_eq_left hlt.le]
      linarith
    · have hnot : ¬k≤j := by omega
      rw [ite_eq_right hlt] at hleft
      rw [ite_eq_right hnot]
      linarith

theorem firstKindNormalizedBoundary_spectral_value (k : Fin N) {x : ℝ} (hx : x∈D.finiteBands) :
    D.firstKindNormalizedBoundary k x=if D.right k≤x then (1:ℝ) else 0 := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun j=>D.right j≤x)
  have hside (j : Fin N) : x≤D.left j ∨ D.right j≤x := by
    by_contra! hno
    exact hx.2 (mem_iUnion.mpr ⟨j,⟨hno.1,hno.2⟩⟩)
  by_cases hS : S.Nonempty
  · let j : Fin N := S.max' hS
    have hjmem : j∈S := Finset.max'_mem S hS
    have hjx : D.right j≤x := (Finset.mem_filter.mp hjmem).2
    have heq : D.firstKindNormalizedBoundary k x=D.firstKindNormalizedBoundary k (D.right j) := by
      apply D.firstKindNormalizedBoundary_eq_of_band k hjx
      intro t ht
      refine ⟨((D.left_pos j).trans (D.width_pos j)).trans ht.1,?_⟩
      intro l
      by_cases hlj : l≤j
      · right
        apply lt_of_le_of_lt _ ht.1
        rcases lt_or_eq_of_le hlj with hlt|he
        · exact ((D.separated l j hlt).trans (D.width_pos j)).le
        · simp [he]
      · left
        have hnot : ¬D.right l≤x := by
          intro hlx
          exact hlj (Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlx⟩))
        exact ht.2.trans_le ((hside l).resolve_right hnot)
    rw [heq,D.firstKindNormalized_right_value]
    have hiff : k≤j ↔ D.right k≤x := by
      constructor
      · intro hkj
        rcases lt_or_eq_of_le hkj with hlt|he
        · exact (((D.separated k j hlt).trans (D.width_pos j)).le).trans hjx
        · simpa [he] using hjx
      · intro hkx
        exact Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkx⟩)
    simp only [hiff]
  · have hnone : ∀j : Fin N,¬D.right j≤x := by
      intro j hj
      exact hS ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    rw [ite_eq_right (hnone k)]
    rw [←D.firstKindNormalizedBoundary_zero k]
    apply D.firstKindNormalizedBoundary_eq_of_band k hx.1
    intro t ht
    exact ⟨ht.1,fun j=>Or.inl (ht.2.trans_le ((hside j).resolve_right (hnone j)))⟩

#print axioms firstKindNormalizedBoundary_eq_of_band
#print axioms firstKindNormalized_initial_band
#print axioms firstKindNormalized_inter_band
#print axioms firstKindNormalized_left_value
#print axioms firstKindNormalized_right_value
#print axioms firstKindNormalizedBoundary_spectral_value

end Cantor.InverseSpectral.Realization.FiniteGapData
