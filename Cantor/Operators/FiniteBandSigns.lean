module

public import Cantor.InverseSpectral.Realization.InitialWeyl
public import Mathlib.Topology.Algebra.Order.Field

/-! # Exact finite bands and the sign of their actual rational Green datum -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def finiteBands : Set ℝ := Ici 0 \ ⋃ j : Fin N, Ioo (D.left j) (D.right j)

def realInitialRational (E : ℝ) : ℝ :=
  E*∏ j : Fin N, ((E-D.right j)/(E-D.left j))

theorem initialRational_eq_prod_all (z : ℂ) :
    D.initialRational z=z*∏ j : Fin N, ((z-(D.right j:ℂ))/(z-(D.left j:ℂ))) := by
  rw [initialRational,D.complexCurve_eq_prod,D.greenNumerator_eq_prod]
  simp_rw [D.divisor_zero]
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib]
  by_cases ha : (∏ j : Fin N, (z-(D.left j:ℂ)))=0
  · simp [ha]
  · field_simp [ha]

theorem initialRational_ofReal (E : ℝ) :
    D.initialRational (E:ℂ)=(D.realInitialRational E:ℂ) := by
  rw [D.initialRational_eq_prod_all,realInitialRational]
  push_cast
  rfl

theorem isClosed_finiteBands : IsClosed D.finiteBands := by
  exact isClosed_Ici.inter ((isOpen_iUnion (fun _ => isOpen_Ioo)).isClosed_compl)

theorem ratio_pos_of_outside {E : ℝ} (j : Fin N)
    (h : E<D.left j ∨ D.right j<E) : 0<(E-D.right j)/(E-D.left j) := by
  rcases h with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (h.trans (D.width_pos j))) (sub_neg.mpr h)
  · exact div_pos (sub_pos.mpr h) (sub_pos.mpr ((D.width_pos j).trans h))

theorem realInitialRational_pos {E : ℝ} (hE : 0<E)
    (hgap : ∀ j, E<D.left j ∨ D.right j<E) : 0<D.realInitialRational E := by
  exact mul_pos hE (Finset.prod_pos (fun j _ => D.ratio_pos_of_outside j (hgap j)))

theorem realInitialRational_neg_of_neg {E : ℝ} (hE : E<0) : D.realInitialRational E<0 := by
  exact mul_neg_of_neg_of_pos hE (Finset.prod_pos
    (fun j _ => D.ratio_pos_of_outside j (Or.inl (hE.trans (D.left_pos j)))))

theorem realInitialRational_neg_of_gap {E : ℝ} (j : Fin N)
    (hE : E∈Ioo (D.left j) (D.right j)) : D.realInitialRational E<0 := by
  have hratio : (E-D.right j)/(E-D.left j)<0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hE.2) (sub_pos.mpr hE.1)
  have hrest : 0<∏ k∈Finset.univ.erase j, ((E-D.right k)/(E-D.left k)) := by
    apply Finset.prod_pos
    intro k hk
    have hkj : k≠j := (Finset.mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · exact D.ratio_pos_of_outside k (Or.inr ((D.separated k j hlt).trans hE.1))
    · exact D.ratio_pos_of_outside k (Or.inl (hE.2.trans (D.separated j k hgt)))
  rw [realInitialRational,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact mul_neg_of_pos_of_neg ((D.left_pos j).trans hE.1) (mul_neg_of_neg_of_pos hratio hrest)

theorem realInitialRational_neg_of_not_mem {E : ℝ} (hE : E∉D.finiteBands) :
    D.realInitialRational E<0 := by
  by_cases hneg : E<0
  · exact D.realInitialRational_neg_of_neg hneg
  · have hgap : E∈⋃ j : Fin N, Ioo (D.left j) (D.right j) := by
      by_contra hn
      exact hE ⟨le_of_not_gt hneg,hn⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hgap
    exact D.realInitialRational_neg_of_gap j hj

end Cantor.InverseSpectral.Realization.FiniteGapData

#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.initialRational_eq_prod_all
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.initialRational_ofReal
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.isClosed_finiteBands
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.realInitialRational_pos
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.realInitialRational_neg_of_neg
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.realInitialRational_neg_of_gap
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.realInitialRational_neg_of_not_mem
