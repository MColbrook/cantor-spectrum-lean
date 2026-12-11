module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.GapIncrements
public import Cantor.InverseSpectral.Comb.CorrectedTransition.BandExpansion

/-! # The actual corrected finite spectrum satisfies the full gap budget

Band expansion uses opposite one-sided inverse limits at its two ends.
Telescoping these actual band inequalities, with the genuine origin and
exterior endpoint estimates, bounds the complete corrected gap sum. No
single-valued continuous inverse on slit bases is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex
open Cantor.InverseSpectral.Realization
open scoped BigOperators

theorem sum_actual_corrected_gap_increment_le {M N : ℕ}
    (G : FiniteGapData M) (K : FiniteGapData N)
    (hsub : G.finiteCombData.domain ⊆ K.finiteCombData.domain)
    (hbase : ∀ k, ∃ j, K.finiteSlitBase k = G.finiteSlitBase j) :
    (∑ j : Fin M, correctedGapIncrement G K j) ≤
      ∑ j : Fin M, (G.right j-G.left j) := by
  cases M with
  | zero => simp
  | succ n =>
    let A : Fin (n+1) → ℝ := fun j =>
      K.leftBoundaryInverse (G.finiteSlitBase j)-G.left j
    let B : Fin (n+1) → ℝ := fun j =>
      K.rightBoundaryInverse (G.finiteSlitBase j)-G.right j
    have hfirst : 0 ≤ A 0 := by
      have h := actual_corrected_band_expansion G K hsub hbase (G.left_pos 0)
        (le_refl 0) (by
          intro x hx
          refine ⟨hx.1,fun j => Or.inl ?_⟩
          apply hx.2.trans_le
          by_cases hj : j=0
          · simp [hj]
          · exact ((G.width_pos 0).trans
              (G.separated 0 j (Fin.pos_iff_ne_zero.mpr hj))).le)
      simp only [Complex.ofReal_zero,G.finiteQuasimomentumExtension_zero,Complex.zero_re,
        K.rightBoundaryInverse_zero,sub_zero] at h
      simpa only [G.finiteQuasimomentumExtension_ofReal,
        G.finiteBoundary_left,Complex.ofReal_re] using h
    have hinter (j : Fin n) : B j.castSucc ≤ A j.succ := by
      have h := actual_corrected_band_expansion G K hsub hbase
        (G.separated j.castSucc j.succ (by exact_mod_cast Nat.lt_succ_self j.val))
        ((G.left_pos _).trans (G.width_pos _)).le (by
          intro x hx
          refine ⟨((G.left_pos _).trans (G.width_pos _)).trans hx.1,?_⟩
          intro k
          by_cases hkj : k ≤ j.castSucc
          · right
            apply lt_of_le_of_lt _ hx.1
            rcases lt_or_eq_of_le hkj with hlt | heq
            · exact ((G.separated k j.castSucc hlt).trans (G.width_pos _)).le
            · simp [heq]
          · left
            have hjk : j.succ ≤ k := by
              simp only [Fin.le_iff_val_le_val,Fin.val_castSucc,Fin.val_succ] at hkj ⊢
              omega
            apply hx.2.trans_le
            rcases lt_or_eq_of_le hjk with hlt | heq
            · exact ((G.width_pos _).trans (G.separated j.succ k hlt)).le
            · simp [heq])
      simpa only [G.finiteQuasimomentumExtension_ofReal,G.finiteBoundary_right,
        G.finiteBoundary_left,Complex.ofReal_re] using h
    have hlast : B (Fin.last n) ≤ 0 := by
      let Y : ℝ := ∑ j : Fin (n+1), G.right j
      have hrightpos (j : Fin (n+1)) : 0 ≤ G.right j :=
        ((G.left_pos j).trans (G.width_pos j)).le
      have hY : 0 ≤ Y := Finset.sum_nonneg (fun j _ => hrightpos j)
      have hgapY (j : Fin (n+1)) : G.right j ≤ Y :=
        Finset.single_le_sum (fun k _ => hrightpos k) (Finset.mem_univ j)
      let X : ℝ := Y+1
      have hYX : Y < X := by dsimp [X]; linarith
      have hX : G.right (Fin.last n) < X := (hgapY _).trans_lt hYX
      have h := actual_corrected_band_expansion G K hsub hbase hX
        ((G.left_pos _).trans (G.width_pos _)).le (by
          intro x hx
          refine ⟨((G.left_pos _).trans (G.width_pos _)).trans hx.1,fun k => Or.inr ?_⟩
          apply lt_of_le_of_lt _ hx.1
          rcases lt_or_eq_of_le (Fin.le_last k) with hlt | heq
          · exact ((G.separated k (Fin.last n) hlt).trans (G.width_pos _)).le
          · simp [heq])
      have hnot : ∀ k, (G.finiteQuasimomentumExtension (X:ℂ)).re ≠ K.finiteSlitBase k := by
        intro k hk
        obtain ⟨j,hj⟩ := hbase k
        have hf := (G.finiteExtension_real_fiber j X).mp (hk.trans hj)
        exact (hgapY j).not_gt (hYX.trans_le hf.2)
      have ho := (K.boundaryInverse_eq_ordinary hnot).1
      have hend := actual_corrected_exterior_endpoint_le G K hsub hbase hY hgapY hYX
      simp only [G.finiteQuasimomentumExtension_ofReal] at hend
      rw [ho] at h
      simp only [G.finiteQuasimomentumExtension_ofReal,G.finiteBoundary_right,
        Complex.ofReal_re] at h
      exact h.trans (sub_nonpos.mpr hend)
    have htel := sum_gap_increment_identity A B
    have hsum : (∑ j : Fin (n+1), (B j-A j)) ≤ 0 := by
      rw [htel]
      have hinner : (∑ j : Fin n, (B j.castSucc-A j.succ)) ≤ 0 :=
        Finset.sum_nonpos (fun j _ => sub_nonpos.mpr (hinter j))
      linarith
    calc
      _ = (∑ j : Fin (n+1), (B j-A j)) + ∑ j : Fin (n+1), (G.right j-G.left j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [A,B,correctedGapIncrement]
        ring
      _ ≤ _ := by linarith

theorem actual_corrected_gap_width_budget {M N : ℕ}
    (G : FiniteGapData M) (K : FiniteGapData N) (e : Fin N → Fin M)
    (he : Function.Injective e)
    (hbase : ∀ k, K.finiteSlitBase k = G.finiteSlitBase (e k))
    (hheight : ∀ k, K.finiteSlitHeight k = G.finiteSlitHeight (e k)) :
    (∑ k : Fin N, (K.right k-K.left k)) ≤
      ∑ j : Fin M, (G.right j-G.left j) := by
  rw [← sum_correctedGapIncrement G K e he hbase]
  exact sum_actual_corrected_gap_increment_le G K
    (domain_subset_physical_corrected G K e hbase hheight)
    (fun k => ⟨e k,hbase k⟩)

#print axioms sum_actual_corrected_gap_increment_le
#print axioms actual_corrected_gap_width_budget

end Cantor.InverseSpectral.Comb
