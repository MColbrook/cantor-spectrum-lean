module

public import Cantor.InverseSpectral.Realization.AbelianBandConstants
public import Cantor.InverseSpectral.Comb.PickBoundaryMonotone
public import Cantor.InverseSpectral.Comb.TransitionEndpoint

/-! # Exact finite gap-budget telescoping for an expanding transition

The actual finite band ordering turns band expansion and the endpoint
estimate into a total image-gap budget. No interval count, spectral
measure or gap budget identity is assumed. The analytic application must
provide its actual transition map and discharge the stated elementary
band-expansion and endpoint hypotheses.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set
open scoped BigOperators

variable {N : ℕ} (D : Realization.FiniteGapData N)

theorem sum_gap_increment_identity {n : ℕ} (A B : Fin (n+1) → ℝ) :
    (∑ j : Fin (n+1), (B j-A j)) =
      B (Fin.last n)-A 0 + ∑ j : Fin n, (B j.castSucc-A j.succ) := by
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ,
    Finset.sum_sub_distrib]
  ring

theorem finite_gap_increment_budget {phi : ℝ → ℝ} {X : ℝ}
    (hzero : phi 0 = 0) (hX : ∀ j, D.right j ≤ X) (hend : phi X ≤ X)
    (hband : ∀ p q : ℝ, p ≤ q →
      (∀ x ∈ Ioo p q, 0 < x ∧ ∀ j, x < D.left j ∨ D.right j < x) →
      phi p-p ≤ phi q-q) :
    (∑ j : Fin N, (phi (D.right j)-phi (D.left j))) ≤
      ∑ j : Fin N, (D.right j-D.left j) := by
  cases N with
  | zero => simp
  | succ n =>
    let A : Fin (n+1) → ℝ := fun j => phi (D.left j)-D.left j
    let B : Fin (n+1) → ℝ := fun j => phi (D.right j)-D.right j
    have hfirst : 0 ≤ A 0 := by
      have h := hband 0 (D.left 0) (D.left_pos 0).le (by
        intro x hx
        refine ⟨hx.1,fun j => Or.inl ?_⟩
        apply hx.2.trans_le
        by_cases hj : j=0
        · simp [hj]
        · exact ((D.width_pos 0).trans (D.separated 0 j (Fin.pos_iff_ne_zero.mpr hj))).le)
      simpa only [hzero,sub_zero] using h
    have hlast : B (Fin.last n) ≤ 0 := by
      have h := hband (D.right (Fin.last n)) X (hX _) (by
        intro x hx
        refine ⟨((D.left_pos _).trans (D.width_pos _)).trans hx.1,fun k => Or.inr ?_⟩
        apply lt_of_le_of_lt _ hx.1
        rcases lt_or_eq_of_le (Fin.le_last k) with hlt | heq
        · exact ((D.separated k (Fin.last n) hlt).trans (D.width_pos _)).le
        · simp [heq])
      exact h.trans (sub_nonpos.mpr hend)
    have hinter (j : Fin n) : B j.castSucc ≤ A j.succ := by
      apply hband _ _ (D.separated j.castSucc j.succ (by exact_mod_cast Nat.lt_succ_self j.val)).le
      intro x hx
      refine ⟨((D.left_pos _).trans (D.width_pos _)).trans hx.1,?_⟩
      intro k
      by_cases hkj : k ≤ j.castSucc
      · right
        apply lt_of_le_of_lt _ hx.1
        rcases lt_or_eq_of_le hkj with hlt | heq
        · exact ((D.separated k j.castSucc hlt).trans (D.width_pos _)).le
        · simp [heq]
      · left
        have hjk : j.succ ≤ k := by
          simp only [Fin.le_iff_val_le_val,Fin.val_castSucc,Fin.val_succ] at hkj ⊢
          omega
        apply hx.2.trans_le
        rcases lt_or_eq_of_le hjk with hlt | heq
        · exact ((D.width_pos _).trans (D.separated j.succ k hlt)).le
        · simp [heq]
    have htel := sum_gap_increment_identity A B
    have hsum : (∑ j : Fin (n+1), (B j-A j)) ≤ 0 := by
      rw [htel]
      have hinner : (∑ j : Fin n, (B j.castSucc-A j.succ)) ≤ 0 :=
        Finset.sum_nonpos (fun j _ => sub_nonpos.mpr (hinter j))
      linarith
    calc
      _ = (∑ j : Fin (n+1), (B j-A j)) + ∑ j : Fin (n+1), (D.right j-D.left j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [A,B]
        ring
      _ ≤ _ := by linarith

theorem retained_finite_gap_increment_budget {phi : ℝ → ℝ} {X : ℝ}
    (hzero : phi 0 = 0) (hX : ∀ j, D.right j ≤ X) (hend : phi X ≤ X)
    (hband : ∀ p q : ℝ, p ≤ q →
      (∀ x ∈ Ioo p q, 0 < x ∧ ∀ j, x < D.left j ∨ D.right j < x) →
      phi p-p ≤ phi q-q)
    (hgap : ∀ j, 0 ≤ phi (D.right j)-phi (D.left j)) (S : Finset (Fin N)) :
    (∑ j ∈ S, (phi (D.right j)-phi (D.left j))) ≤
      ∑ j : Fin N, (D.right j-D.left j) := by
  apply le_trans _ (finite_gap_increment_budget D hzero hX hend hband)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ => hgap j)

theorem pick_transition_expands_real_band {F : ℂ → ℂ} {a b : ℝ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hIm : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, z.im ≤ (F z).im)
    (hreal : ∀ x ∈ Icc a b, (F (x:ℂ)).im = 0) (hab : a ≤ b) :
    (F (a:ℂ)).re-a ≤ (F (b:ℂ)).re-b := by
  have hmono := monotoneOn_real_boundary_of_pick (hFc.sub continuousOn_id)
    (hFd.sub differentiableOn_id)
    (fun z hz => by simpa only [Pi.sub_apply,id_eq,Complex.sub_im,sub_nonneg] using! hIm z hz)
    (a:=a) (b:=b) (by intro x hx; simp only [Pi.sub_apply,id_eq,Complex.sub_im,hreal x hx,Complex.ofReal_im,sub_self])
  simpa only [Pi.sub_apply,id_eq,Complex.sub_re,Complex.ofReal_re] using!
    hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

#print axioms sum_gap_increment_identity
#print axioms finite_gap_increment_budget
#print axioms retained_finite_gap_increment_budget
#print axioms pick_transition_expands_real_band

end Cantor.InverseSpectral.Comb
