module

public import Cantor.InverseSpectral.HomogeneousPW.SquareMass
public import Cantor.InverseSpectral.HomogeneousPW.AllocationFrontier

/-! # Finite boundary exceptions remain null after squaring

Each real point has at most two square roots. Thus the finite allocation
frontiers remain a null exceptional set under the square pullback; no
general claim that preimages preserve null sets is used.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real
open scoped BigOperators

theorem finite_square_preimage {S : Set ℝ} (hS : S.Finite) :
    ((fun x:ℝ=>x^2) ⁻¹' S).Finite := by
  apply ((hS.image Real.sqrt).union (hS.image (fun t=>-Real.sqrt t))).subset
  intro x hx
  by_cases hx0 : 0≤x
  · exact Or.inl ⟨x^2,hx,Real.sqrt_sq hx0⟩
  · apply Or.inr
    refine ⟨x^2,hx,?_⟩
    change -Real.sqrt (x^2)=x
    rw [Real.sqrt_sq_eq_abs,abs_of_neg (lt_of_not_ge hx0),neg_neg]

theorem ae_square_closure_indicators_eq {J : Type*} [Fintype J] (A : J→Set ℝ)
    (hfront : ∀j,(frontier (A j)).Finite) :
    ∀ᵐx:ℝ,∀j,(closure (A j)).indicator (fun _=>(1:ℝ)) (x^2)=
      (A j).indicator (fun _=>(1:ℝ)) (x^2) := by
  classical
  let S : Set ℝ:=⋃j,frontier (A j)
  have hS : S.Finite:=Set.finite_iUnion hfront
  have hnull : volume ((fun x:ℝ=>x^2) ⁻¹' S)=0:=(finite_square_preimage hS).measure_zero volume
  have havoid : ∀ᵐx:ℝ,x^2∉S := by
    rw [ae_iff]
    simpa only [not_not,Set.preimage] using hnull
  filter_upwards [havoid] with x hx j
  have hj : x^2∉frontier (A j):=fun h=>hx (mem_iUnion.mpr ⟨j,h⟩)
  have heq : x^2∈closure (A j) ↔ x^2∈A j := by
    constructor
    · intro hc
      by_contra hn
      apply hj
      exact ⟨hc,fun hi=>hn (interior_subset hi)⟩
    · intro h; exact subset_closure h
  simp only [Set.indicator_apply,heq]

#print axioms finite_square_preimage
#print axioms ae_square_closure_indicators_eq

end Cantor.InverseSpectral.HomogeneousPW
