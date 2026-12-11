module

public import Cantor.InverseSpectral.InfiniteAbel.KernelFactorCarrier

/-! # Exact raw Green formula away from the finite node and reference

The globally regularized squared modulus agrees with the literal source
rational modulus and Green exponents whenever its apparent singularities
are absent. Endpoint nodes have identically zero actual Green potential.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal Classical

theorem kernelFactorSquare_eq_raw {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
    (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hmin : IsLeast E 0) {c x : ℝ} (positive : Bool) {z : ℂ}
    (hzc : z≠(c : ℂ)) (hzx : z≠(x : ℂ)) :
    kernelFactorSquare E D c x positive z=
      (((c+1)/(x+1))*‖z-(x : ℂ)‖/‖z-(c : ℂ)‖)*
        Real.exp (-originalDenjoyGreen D c z+
          if positive then -originalDenjoyGreen D x z else originalDenjoyGreen D x z) := by
  have hnC : 0<‖z-(c : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
  have hnX : 0<‖z-(x : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  have hRc := originalGreenRegularPart_of_ne D c hzc
  have hRx := originalGreenRegularPart_of_ne D x hzx
  by_cases hx : x∈E
  · have hG := originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hx z
    cases positive <;> simp only [kernelFactorSquare,if_pos hx,Bool.false_eq_true,if_false,if_true,
      hRc,hG,neg_zero,add_zero,neg_add,Real.exp_neg,Real.exp_add,Real.exp_log hnC]
    all_goals ring
  · cases positive <;> simp only [kernelFactorSquare,if_neg hx,Bool.false_eq_true,if_false,if_true,
      hRc,hRx,neg_add,Real.exp_sub,Real.exp_add,Real.exp_neg,Real.exp_log hnC,Real.exp_log hnX]
    all_goals field_simp [ne_of_gt hnC,ne_of_gt hnX]

#print axioms kernelFactorSquare_eq_raw

end Cantor.InverseSpectral.InfiniteAbel
