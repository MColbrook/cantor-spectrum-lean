module

public import Cantor.InverseSpectral.InfiniteAbel.KernelFactorModulus

/-! # Exact full carrier trace of the genuine squared factor modulus

The actual Green potential vanishes on the original carrier. Its true
regular part therefore equals the explicit logarithm there. Both sheets
and spectral endpoints give the same continuous rational boundary weight.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal Classical

theorem kernelFactorSquare_on_carrier {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
    (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hmin : IsLeast E 0) {c x t : ℝ} (hc : (c : ℂ)∈(realCarrier E)ᶜ)
    (positive : Bool) (ht : t∈E) :
    kernelFactorSquare E D c x positive (t : ℂ)=
      ((c+1)/(x+1))*‖(t : ℂ)-(x : ℂ)‖/‖(t : ℂ)-(c : ℂ)‖ := by
  have htc : (t : ℂ)≠(c : ℂ) := fun heq=>hc (heq ▸ ⟨by simp,ht⟩)
  have hnC : 0<‖(t : ℂ)-(c : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htc)
  have hRc : originalGreenRegularPart D c (t : ℂ)=Real.log ‖(t : ℂ)-(c : ℂ)‖ := by
    rw [originalGreenRegularPart_of_ne D c htc,
      originalDenjoyGreen_zero_on_original enum D labels ha hb hmin c (by exact ⟨by simp,ht⟩),zero_add]
  by_cases hx : x∈E
  · simp only [kernelFactorSquare,if_pos hx,hRc,Real.exp_neg,Real.exp_log hnC]
    ring
  · have htx : (t : ℂ)≠(x : ℂ) := by
      intro heq
      have hR := congrArg Complex.re heq
      simp only [ofReal_re] at hR
      exact hx (hR ▸ ht)
    have hnX : 0<‖(t : ℂ)-(x : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htx)
    have hRx : originalGreenRegularPart D x (t : ℂ)=Real.log ‖(t : ℂ)-(x : ℂ)‖ := by
      rw [originalGreenRegularPart_of_ne D x htx,
        originalDenjoyGreen_zero_on_original enum D labels ha hb hmin x (by exact ⟨by simp,ht⟩),zero_add]
    cases positive <;> simp only [kernelFactorSquare,if_neg hx,Bool.false_eq_true,if_false,if_true,
      hRc,hRx,Real.exp_sub,Real.exp_add,Real.exp_neg,Real.exp_log hnC,Real.exp_log hnX]
    · ring
    · field_simp [ne_of_gt hnC,ne_of_gt hnX]

theorem gap_boundary_ratio_nonneg {E : Set ℝ} (g : ComplementaryGap E) {c x t : ℝ}
    (hc : c∈g.carrier) (hx : x∈Icc g.left g.right) (ht : t∈E) : 0≤(t-x)/(t-c) := by
  have hout : t≤g.left ∨ g.right≤t := by
    by_contra hn
    push_neg at hn
    exact g.not_mem hn ht
  rcases hout with hleft | hright
  · exact div_nonneg_iff.mpr (Or.inr ⟨by linarith [hx.1],by linarith [hc.1]⟩)
  · exact div_nonneg (by linarith [hx.2]) (by linarith [hc.2])

#print axioms kernelFactorSquare_on_carrier
#print axioms gap_boundary_ratio_nonneg

end Cantor.InverseSpectral.InfiniteAbel
