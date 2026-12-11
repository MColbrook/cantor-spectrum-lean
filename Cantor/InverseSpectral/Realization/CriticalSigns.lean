module

public import Cantor.InverseSpectral.Realization.FiniteEdgeAngles

/-! # Exact signed critical-polynomial values on the two halves of a gap -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def criticalGapSign (_D : FiniteGapData N) (j : Fin N) : ℝ :=
  ∏k∈Finset.univ.erase j, if k<j then 1 else -1

theorem criticalGapSign_sq (j : Fin N) : (D.criticalGapSign j)^2=1 := by
  rw [criticalGapSign,← Finset.prod_pow]
  have h : ∀k : Fin N, ((if k<j then (1 : ℝ) else -1)^2)=1 := by intro k; split_ifs <;> norm_num
  simp_rw [h]
  simp

theorem abs_criticalGapSign (j : Fin N) : |D.criticalGapSign j|=1 := by
  have h := D.criticalGapSign_sq j
  have he : (D.criticalGapSign j)^2=(1 : ℝ)^2 := by simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> rw [h] <;> norm_num

theorem critical_signed_removed_pos (j : Fin N) {x : ℝ}
    (hx : x∈Icc (D.left j) (D.right j)) :
    0<D.criticalGapSign j*(∏k∈Finset.univ.erase j, (x-D.criticalRoot k)) := by
  rw [criticalGapSign,← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro k hk
  have hkj : k≠j := (Finset.mem_erase.mp hk).1
  by_cases hlt : k<j
  · rw [ite_eq_left hlt,one_mul]
    exact sub_pos.mpr ((D.criticalRoot_mem k).2.trans ((D.separated k j hlt).trans_le hx.1))
  · have hgt : j<k := lt_of_le_of_ne (le_of_not_gt hlt) hkj.symm
    rw [ite_eq_right hlt,neg_one_mul]
    exact neg_pos.mpr (sub_neg.mpr (hx.2.trans_lt
      ((D.separated j k hgt).trans (D.criticalRoot_mem k).1)))

theorem critical_signed_eval (j : Fin N) (x : ℝ) :
    D.criticalGapSign j*D.criticalPolynomial.eval x=
      (x-D.criticalRoot j)*(D.criticalGapSign j*
        (∏k∈Finset.univ.erase j, (x-D.criticalRoot k))) := by
  rw [D.criticalPolynomial_eval_eq_prod,← Finset.mul_prod_erase Finset.univ
    (fun k : Fin N => x-D.criticalRoot k) (Finset.mem_univ j)]
  ring

theorem abs_critical_eval_left (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.criticalRoot j)) :
    |D.criticalPolynomial.eval x|= -D.criticalGapSign j*D.criticalPolynomial.eval x := by
  have hneg : D.criticalGapSign j*D.criticalPolynomial.eval x<0 := by
    rw [D.critical_signed_eval]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx.2)
      (D.critical_signed_removed_pos j ⟨hx.1.le,hx.2.le.trans (D.criticalRoot_mem j).2.le⟩)
  calc
    _ = |D.criticalGapSign j*D.criticalPolynomial.eval x| := by rw [abs_mul,D.abs_criticalGapSign,one_mul]
    _ = -(D.criticalGapSign j*D.criticalPolynomial.eval x) := abs_of_neg hneg
    _ = _ := by ring

theorem abs_critical_eval_right (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.criticalRoot j) (D.right j)) :
    |D.criticalPolynomial.eval x|=D.criticalGapSign j*D.criticalPolynomial.eval x := by
  have hpos : 0<D.criticalGapSign j*D.criticalPolynomial.eval x := by
    rw [D.critical_signed_eval]
    exact mul_pos (sub_pos.mpr hx.1)
      (D.critical_signed_removed_pos j ⟨(D.criticalRoot_mem j).1.le.trans hx.1.le,hx.2.le⟩)
  calc
    _ = |D.criticalGapSign j*D.criticalPolynomial.eval x| := by rw [abs_mul,D.abs_criticalGapSign,one_mul]
    _ = _ := abs_of_pos hpos

#print axioms criticalGapSign_sq
#print axioms abs_criticalGapSign
#print axioms critical_signed_removed_pos
#print axioms critical_signed_eval
#print axioms abs_critical_eval_left
#print axioms abs_critical_eval_right

end Cantor.InverseSpectral.Realization.FiniteGapData
