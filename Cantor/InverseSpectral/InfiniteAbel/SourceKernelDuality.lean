module

public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelBranch

/-! # Exact duality of the literal source kernels

Negating divisor angles preserves every node and reverses the signed
Green term. At zero sine the node is an actual spectral endpoint, so
its actual Green logarithm is zero; the sheet convention adds no term.
Consequently the two literal kernels multiply to the normalized rational
product times the Green-critical reference product, with no extra
reference factor. This is the algebraic identity used in the direct
Cauchy evaluation argument, not an evaluation assumption.

The definitions and convergent products are those constructed from
Yuditskii (2010), equation (1.7), in SourceKernelBranch.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set
open Cantor.Operators Cantor.MainAssembly

theorem gapNode_neg_angle (a b : ℝ) (theta : Real.Angle) :
    gapNode a b (-theta)=gapNode a b theta := by
  simp only [gapNode,Real.Angle.cos_neg]

theorem gapNode_mem_of_sin_zero {E : Set ℝ} (g : ComplementaryGap E)
    {theta : Real.Angle} (hs : theta.sin=0) : gapNode g.left g.right theta∈E := by
  have hcircle := Real.Angle.cos_sq_add_sin_sq theta
  have hcos : theta.cos=1 ∨ theta.cos= -1 := by
    rw [hs] at hcircle
    rcases le_total 0 theta.cos with h|h
    · left;nlinarith
    · right;nlinarith
  rcases hcos with hc|hc
  · simpa only [gapNode,hc,sub_self,mul_zero,zero_div,add_zero] using g.left_mem
  · have hn : gapNode g.left g.right theta=g.right := by rw [gapNode,hc];ring
    rw [hn]
    exact g.right_mem

#print axioms gapNode_neg_angle
#print axioms gapNode_mem_of_sin_zero

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem nodeGreenTerm_neg_divisor (theta : Divisors ℕ) (j : ℕ) (z : ℂ) :
    d.nodeGreenTerm hE hmin hU j (-theta) z= -d.nodeGreenTerm hE hmin hU j theta z := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  let x : ℝ := gapNode (d.enumeration j).left (d.enumeration j).right (theta j)
  have hx0 : 0≤x := (hmin.2 (d.enumeration j).left_mem).trans
    (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1
  let L : ℂ := negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos hden0 x hx0 z
  change divisorSheetSign (-(theta j))*negativeBaseGreenLog d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin hU d.densityConstant_pos hden0
    (gapNode (d.enumeration j).left (d.enumeration j).right (-(theta j))) _ z=
      -(divisorSheetSign (theta j)*L)
  simp only [gapNode_neg_angle]
  change divisorSheetSign (-(theta j))*L= -(divisorSheetSign (theta j)*L)
  by_cases hs : (theta j).sin=0
  · have hxE : x∈E := gapNode_mem_of_sin_zero (d.enumeration j) hs
    have hL : L=0 := congrFun (negativeBaseGreenLog_eq_zero_of_mem d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos hden0 hx0 hxE) z
    simp only [hL,mul_zero,neg_zero]
  · by_cases hp : 0≤(theta j).sin
    · have hpos : 0<(theta j).sin := lt_of_le_of_ne hp (Ne.symm hs)
      have hneg : ¬0≤(-(theta j)).sin := by rw [Real.Angle.sin_neg];linarith
      simp only [divisorSheetSign,if_pos hp,if_neg hneg,neg_one_mul,one_mul]
    · have hneg : 0≤(-(theta j)).sin := by rw [Real.Angle.sin_neg];linarith
      simp only [divisorSheetSign,if_neg hp,if_pos hneg,neg_one_mul,one_mul,neg_neg]

theorem nodeGreenLog_neg_divisor (theta : Divisors ℕ) (z : ℂ) :
    d.nodeGreenLog hE hmin hU (-theta) z= -d.nodeGreenLog hE hmin hU theta z := by
  change (∑'j,d.nodeGreenTerm hE hmin hU j (-theta) z)= -(∑'j,d.nodeGreenTerm hE hmin hU j theta z)
  simp_rw [d.nodeGreenTerm_neg_divisor hE hmin hU]
  exact tsum_neg

theorem greenRationalLog_neg_divisor (theta : Divisors ℕ) (z : ℂ) :
    d.greenRationalLog hE hmin hU (-theta) z=d.greenRationalLog hE hmin hU theta z := by
  unfold greenRationalLog
  apply tsum_congr
  intro j
  change normalizedNodeLog (gapNode _ _ (-(theta j))) _ z=normalizedNodeLog (gapNode _ _ (theta j)) _ z
  rw [gapNode_neg_angle]

theorem sourceKernelBranch_duality (theta : Divisors ℕ) (z : ℂ) :
    d.sourceKernelBranch hE hmin hU theta z*d.sourceKernelBranch hE hmin hU (-theta) z=
      d.greenRationalProduct hE hmin hU theta z*d.referenceGreenProduct hE hmin hU z := by
  unfold sourceKernelBranch sourceKernelLog
  rw [d.greenRationalLog_neg_divisor hE hmin hU,d.nodeGreenLog_neg_divisor hE hmin hU,
    ←Complex.exp_add]
  unfold greenRationalProduct referenceGreenProduct
  rw [←Complex.exp_add]
  congr 1
  ring

#print axioms nodeGreenTerm_neg_divisor
#print axioms nodeGreenLog_neg_divisor
#print axioms greenRationalLog_neg_divisor
#print axioms sourceKernelBranch_duality

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
