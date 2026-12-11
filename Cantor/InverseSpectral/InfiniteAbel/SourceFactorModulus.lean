module

public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelBranch
public import Cantor.InverseSpectral.InfiniteAbel.NodeLogModulus
public import Cantor.InverseSpectral.InfiniteAbel.FiniteKernelModulus

/-! # The finite source branch has exactly the genuine regularized modulus

The literal equation (1.7) half-sum factor, with the original sheet sign,
is identified with the globally continuous, bounded and subharmonic
factor already proved from actual Green regular parts. This is an exact
formula, not a modulus hypothesis of a later majorant theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators Classical

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem sourceKernelTerm_norm_sq (j : ℕ) (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    ‖Complex.exp (d.sourceKernelTerm hE hmin hU j theta z)‖^2=
      kernelFactorSquare E d.original (d.greenReference hE hmin hU j)
        (gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
        (decide (0≤(theta j).sin)) z := by
  let c : ℝ := d.greenReference hE hmin hU j
  let x : ℝ := gapNode (d.enumeration j).left (d.enumeration j).right (theta j)
  have hc := d.greenReference_in_gap hE hmin hU j
  have hx := gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)
  have hc0 : 0≤c := (hmin.2 (d.enumeration j).left_mem).trans hc.1.le
  have hx0 : 0≤x := (hmin.2 (d.enumeration j).left_mem).trans hx.1
  have hzc : z≠(c : ℂ) := fun heq=>hz (heq ▸ ⟨by simp,by exact_mod_cast hc0⟩)
  have hzx : z≠(x : ℂ) := fun heq=>hz (heq ▸ ⟨by simp,by exact_mod_cast hx0⟩)
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  let Lx : ℂ→ℂ := negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos hden0 x hx0
  have hRat : ‖Complex.exp (d.greenRationalTerm hE hmin hU j theta z)‖=
      ((c+1)/(x+1))*‖z-(x : ℂ)‖/‖z-(c : ℂ)‖ := norm_exp_normalizedNodeLog hx0 hc0 hz
  have hRef : (d.referenceGreenTerm hE hmin hU j z).re= -originalDenjoyGreen d.original c z :=
    (negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos hden0 c hc0).2.1 z hz
  have hRefNorm : ‖Complex.exp (d.referenceGreenTerm hE hmin hU j z)‖=
      Real.exp (-originalDenjoyGreen d.original c z) := by rw [Complex.norm_exp,hRef]
  have hNode : d.nodeGreenTerm hE hmin hU j theta z=divisorSheetSign (theta j)*Lx z := rfl
  have hNodeRe : (Lx z).re= -originalDenjoyGreen d.original x z :=
    (negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos hden0 x hx0).2.1 z hz
  rw [kernelFactorSquare_eq_raw d.enumeration d.original d.labels d.original_left d.original_right hmin
    (decide (0≤(theta j).sin)) hzc hzx]
  change ‖Complex.exp ((d.greenRationalTerm hE hmin hU j theta z+d.referenceGreenTerm hE hmin hU j z+
      d.nodeGreenTerm hE hmin hU j theta z)/2)‖^2=_
  rw [exp_half_sum_norm_sq,hRat,hRefNorm,hNode]
  by_cases hs : 0≤(theta j).sin
  · simp only [divisorSheetSign,if_pos hs,one_mul,Complex.norm_exp,hNodeRe,hs,decide_true,if_true]
    rw [Real.exp_add]
    ring
  · simp only [divisorSheetSign,if_neg hs,neg_one_mul,Complex.norm_exp,neg_re,hNodeRe,neg_neg,hs,decide_false,
      Bool.false_eq_true,if_false]
    rw [Real.exp_add]
    ring

#print axioms sourceKernelTerm_norm_sq

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
