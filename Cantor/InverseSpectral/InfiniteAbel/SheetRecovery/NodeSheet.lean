module

public import Cantor.InverseSpectral.InfiniteAbel.SheetRecovery.Continuity

/-! # The actual selected-node zero detects the source sheet

An interior node on the positive sheet is a genuine zero; on the
negative sheet its regularized factor and its entire other-gap tail
are strictly positive. Actual continuity carries a norm comparison
from the free cut to the real node, including tangential approaches.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set
open Cantor.InverseSpectral.Realization

theorem kernelFactorSquare_at_interior_node_zero_iff {E : Set ℝ}
    (D : ∀n,FiniteGapData n) {c x : ℝ} (hc0 : 0≤c) (hx0 : 0≤x)
    (hx : x∉E) (positive : Bool) :
    kernelFactorSquare E D c x positive (x:ℂ)=0 ↔ positive=true := by
  have hN : 0<(c+1)/(x+1) := by positivity
  cases positive
  · simp only [kernelFactorSquare,if_neg hx,Bool.false_eq_true,if_false]
    exact iff_false_intro (ne_of_gt (mul_pos hN (Real.exp_pos _)))
  · simp only [kernelFactorSquare,if_neg hx,ite_true,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),
      mul_zero,zero_mul]

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem sourceSquareLimit_node_zero_iff
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta : Divisors ℕ) (k : ℕ)
    (hx : gapNode (d.enumeration k).left (d.enumeration k).right (theta k)∈(d.enumeration k).carrier) :
    d.sourceSquareLimit hE hmin hU theta
      (gapNode (d.enumeration k).left (d.enumeration k).right (theta k):ℂ)=0 ↔ 0≤(theta k).sin := by
  obtain ⟨P,hP,hfactor⟩ := d.sourceSquareLimit_gap_factorization hE hmin hU hgap theta k hx
  rw [hfactor,mul_eq_zero]
  simp only [ne_of_gt hP,or_false]
  have hc0 : 0≤d.greenReference hE hmin hU k :=
    (hmin.2 (d.enumeration k).left_mem).trans (d.greenReference_in_gap hE hmin hU k).1.le
  have hx0 : 0≤gapNode (d.enumeration k).left (d.enumeration k).right (theta k) :=
    (hmin.2 (d.enumeration k).left_mem).trans hx.1.le
  exact (kernelFactorSquare_at_interior_node_zero_iff d.original hc0 hx0
    ((d.enumeration k).not_mem hx) (decide (0≤(theta k).sin))).trans (by simp)

theorem sourceSquareLimit_proportional_at_real_point
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta psi : Divisors ℕ) {A : ℝ}
    (hcut : ∀z : ℂ,z∉realRay 0 →
      ‖d.sourceKernelBranch hE hmin hU theta z‖^2=A*‖d.sourceKernelBranch hE hmin hU psi z‖^2)
    {y : ℝ} (hy : y∉E) :
    d.sourceSquareLimit hE hmin hU theta (y:ℂ)=A*d.sourceSquareLimit hE hmin hU psi (y:ℂ) := by
  have hyO : (y:ℂ)∈(realCarrier E)ᶜ := fun h => hy h.2
  have htheta := d.continuousAt_sourceSquareLimit hE hmin hU hgap theta hyO
  have hpsi : ContinuousAt (fun z => A*d.sourceSquareLimit hE hmin hU psi z) (y:ℂ) :=
    continuousAt_const.mul (d.continuousAt_sourceSquareLimit hE hmin hU hgap psi hyO)
  have hpath : Tendsto (fun t : ℝ => (y:ℂ)+(t:ℂ)*I) (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ)) := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      (((Complex.continuous_ofReal.tendsto 0).mul_const I).const_add (y:ℂ)).mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ => d.sourceSquareLimit hE hmin hU theta ((y:ℂ)+(t:ℂ)*I))=ᶠ[𝓝[>] (0:ℝ)]
      (fun t => A*d.sourceSquareLimit hE hmin hU psi ((y:ℂ)+(t:ℂ)*I)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0<(((y:ℂ)+(t:ℂ)*I)).im := by simpa using ht
    have hfree : (y:ℂ)+(t:ℂ)*I∉realRay 0 := fun h => hpos.ne' h.1
    rw [d.sourceSquareLimit_eq_slit hE hmin hU theta hfree,
      d.sourceSquareLimit_eq_slit hE hmin hU psi hfree]
    exact hcut _ hfree
  exact tendsto_nhds_unique (htheta.tendsto.comp hpath) ((hpsi.tendsto.comp hpath).congr' heq.symm)

theorem same_source_sheet_of_nodes_and_proportional_norms
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta psi : Divisors ℕ) {A : ℝ} (hA : 0<A)
    (hcut : ∀z : ℂ,z∉realRay 0 →
      ‖d.sourceKernelBranch hE hmin hU theta z‖^2=A*‖d.sourceKernelBranch hE hmin hU psi z‖^2)
    (hnodes : ∀j,gapNode (d.enumeration j).left (d.enumeration j).right (theta j)=
      gapNode (d.enumeration j).left (d.enumeration j).right (psi j))
    (k : ℕ) (hx : gapNode (d.enumeration k).left (d.enumeration k).right (theta k)∈(d.enumeration k).carrier) :
    0≤(theta k).sin ↔ 0≤(psi k).sin := by
  have hxnot := (d.enumeration k).not_mem hx
  have hEq := d.sourceSquareLimit_proportional_at_real_point hE hmin hU hgap theta psi hcut hxnot
  have hzero : d.sourceSquareLimit hE hmin hU theta
      (gapNode (d.enumeration k).left (d.enumeration k).right (theta k):ℂ)=0 ↔
      d.sourceSquareLimit hE hmin hU psi
        (gapNode (d.enumeration k).left (d.enumeration k).right (psi k):ℂ)=0 := by
    rw [hEq,hnodes k,mul_eq_zero]
    simp only [ne_of_gt hA,false_or]
  exact (d.sourceSquareLimit_node_zero_iff hE hmin hU hgap theta k hx).symm.trans
    (hzero.trans (d.sourceSquareLimit_node_zero_iff hE hmin hU hgap psi k ((hnodes k) ▸ hx)))

#print axioms Cantor.InverseSpectral.InfiniteAbel.kernelFactorSquare_at_interior_node_zero_iff
#print axioms sourceSquareLimit_node_zero_iff
#print axioms sourceSquareLimit_proportional_at_real_point
#print axioms same_source_sheet_of_nodes_and_proportional_norms

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
