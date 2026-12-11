module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-! # Positive barycentric weights for strictly interlacing real nodes

The zeros lie one in each interval between consecutive nodes. Matching the
other nodes by `Fin.succAbove` expresses every barycentric residue as a
product of positive ratios. Empty zero families are included.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral

open Set Polynomial
open scoped BigOperators

structure InterlacingData (n : ℕ) where
  node : Fin (n+1) → ℝ
  zero : Fin n → ℝ
  node_strictMono : StrictMono node
  between : ∀ i : Fin n, node i.castSucc < zero i ∧ zero i < node i.succ

namespace InterlacingData

variable {n : ℕ} (D : InterlacingData n)

def weight (j : Fin (n+1)) : ℝ :=
  ∏ i : Fin n, (D.node j-D.zero i)/(D.node j-D.node (j.succAbove i))

theorem ratio_pos (j : Fin (n+1)) (i : Fin n) :
    0 < (D.node j-D.zero i)/(D.node j-D.node (j.succAbove i)) := by
  by_cases h : i.castSucc<j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    apply div_pos
    · exact sub_pos.mpr ((D.between i).2.trans_le
        (D.node_strictMono.monotone (Fin.castSucc_lt_iff_succ_le.mp h)))
    · exact sub_pos.mpr (D.node_strictMono h)
  · have hj : j ≤ i.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ hj]
    apply div_pos_of_neg_of_neg
    · exact sub_neg.mpr ((D.node_strictMono.monotone hj).trans_lt (D.between i).1)
    · apply sub_neg.mpr
      apply D.node_strictMono
      exact hj.trans_lt (by simp)

theorem weight_pos (j : Fin (n+1)) : 0<D.weight j :=
  Finset.prod_pos (fun i _ => D.ratio_pos j i)

theorem prod_erase_eq_prod_succAbove {M : Type*} [CommMonoid M]
    (f : Fin (n+1) → M) (j : Fin (n+1)) :
    (∏ k ∈ Finset.univ.erase j, f k)=∏ i : Fin n, f (j.succAbove i) := by
  rw [Fin.univ_succAbove n j,Finset.erase_cons]
  simp only [Finset.prod_map,Fin.coe_succAboveEmb]

theorem weight_eq_quotient (j : Fin (n+1)) :
    D.weight j = (∏ i : Fin n, (D.node j-D.zero i))/
      (∏ k ∈ Finset.univ.erase j, (D.node j-D.node k)) := by
  rw [prod_erase_eq_prod_succAbove (fun k : Fin (n+1) => D.node j-D.node k) j]
  simp only [weight,Finset.prod_div_distrib]

#print axioms ratio_pos
#print axioms weight_pos
#print axioms prod_erase_eq_prod_succAbove
#print axioms weight_eq_quotient

end InterlacingData
end Cantor.InverseSpectral
