module

public import Cantor.InverseSpectral.Comb.FiniteEndpointLocalization

/-! # Uniform actual prevertex localization from a finite physical gap budget

Real-band expansion telescopes from the actual origin. Every square-root
gap width is at most the square root of the total physical gap budget.
Thus fixed genus and bounded slit bases bound every physical endpoint,
uniformly over varying slit heights and positions. The deliberately
coarse genus-dependent bound is sufficient for fixed-genus compactness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N) {G : ℝ}
  (hG : (∑j : Fin N,(D.right j-D.left j)) ≤ G)

include hG

theorem finite_gap_width_le_budget (j : Fin N) : D.right j-D.left j ≤ G :=
  (Finset.single_le_sum (fun k _ => (sub_pos.mpr (D.width_pos k)).le)
    (Finset.mem_univ j)).trans hG

theorem sqrt_gap_width_le_sqrt_budget (j : Fin N) :
    Real.sqrt (D.right j)-Real.sqrt (D.left j) ≤ Real.sqrt G := by
  have hg0 : 0 ≤ G :=
    (Finset.sum_nonneg (fun k _ => (sub_pos.mpr (D.width_pos k)).le)).trans hG
  have ha0 := (D.left_pos j).le
  have hb0 := ((D.left_pos j).trans (D.width_pos j)).le
  have hw := D.finite_gap_width_le_budget hG j
  nlinarith [Real.sq_sqrt ha0,Real.sq_sqrt hb0,Real.sq_sqrt hg0,
    Real.sqrt_nonneg (D.left j),Real.sqrt_nonneg (D.right j),Real.sqrt_nonneg G,
    mul_nonneg (Real.sqrt_nonneg (D.left j)) (Real.sqrt_nonneg G)]

theorem sqrt_left_le_base_add_index_budget (j : Fin N) :
    Real.sqrt (D.left j) ≤ D.finiteSlitBase j+(j.val:ℝ)*Real.sqrt G := by
  have aux : ∀n : ℕ,∀j : Fin N,j.val = n →
      Real.sqrt (D.left j) ≤ D.finiteSlitBase j+(n:ℝ)*Real.sqrt G := by
    intro n
    induction n with
    | zero =>
      intro j hj
      simpa only [Nat.cast_zero,zero_mul,add_zero] using D.sqrt_initial_band_bound j hj
    | succ n ih =>
      intro j hj
      let i : Fin N := ⟨n,by omega⟩
      have hij : i.val+1 = j.val := by dsimp [i];omega
      have hprev := ih i rfl
      have hband := D.sqrt_consecutive_band_bound hij
      have hwidth := D.sqrt_gap_width_le_sqrt_budget hG i
      simp only [Nat.cast_succ]
      nlinarith
  exact aux j.val j rfl

theorem sqrt_left_le_base_add_genus_budget (j : Fin N) :
    Real.sqrt (D.left j) ≤ D.finiteSlitBase j+(N:ℝ)*Real.sqrt G := by
  have hindex : (j.val:ℝ) ≤ (N:ℝ) := by exact_mod_cast j.isLt.le
  have hprev := D.sqrt_left_le_base_add_index_budget hG j
  have hprod := mul_le_mul_of_nonneg_right hindex (Real.sqrt_nonneg G)
  linarith

theorem right_le_base_genus_budget (j : Fin N) :
    D.right j ≤ (D.finiteSlitBase j+(N:ℝ)*Real.sqrt G)^2+G := by
  have hroot := D.sqrt_left_le_base_add_genus_budget hG j
  have hu : 0 ≤ D.finiteSlitBase j := (D.finiteSlitBase_pos j).le
  have hupper : 0 ≤ D.finiteSlitBase j+(N:ℝ)*Real.sqrt G := by positivity
  have hsqrt := Real.sqrt_nonneg (D.left j)
  have hsquare := Real.sq_sqrt (D.left_pos j).le
  have hprod := mul_nonneg (sub_nonneg.mpr hroot) (add_nonneg hupper hsqrt)
  have hwidth := D.finite_gap_width_le_budget hG j
  nlinarith

theorem right_le_uniform_base_genus_budget {U : ℝ}
    (hbase : ∀j : Fin N,D.finiteSlitBase j ≤ U) (j : Fin N) :
    D.right j ≤ (U+(N:ℝ)*Real.sqrt G)^2+G := by
  have hroot := D.sqrt_left_le_base_add_genus_budget hG j
  have hroot' : Real.sqrt (D.left j) ≤ U+(N:ℝ)*Real.sqrt G := by
    linarith [hbase j]
  have hu : 0 ≤ U := (D.finiteSlitBase_pos j).le.trans (hbase j)
  have hupper : 0 ≤ U+(N:ℝ)*Real.sqrt G := by positivity
  have hsqrt := Real.sqrt_nonneg (D.left j)
  have hsquare := Real.sq_sqrt (D.left_pos j).le
  have hprod := mul_nonneg (sub_nonneg.mpr hroot') (add_nonneg hupper hsqrt)
  have hwidth := D.finite_gap_width_le_budget hG j
  nlinarith

#print axioms finite_gap_width_le_budget
#print axioms sqrt_gap_width_le_sqrt_budget
#print axioms sqrt_left_le_base_add_index_budget
#print axioms sqrt_left_le_base_add_genus_budget
#print axioms right_le_base_genus_budget
#print axioms right_le_uniform_base_genus_budget

end Cantor.InverseSpectral.Realization.FiniteGapData
