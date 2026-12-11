module

public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseGreenConjugation
public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelBranch

/-! # Actual conjugation of the literal normalized source kernel

Real-part rigidity first proves reflection of the normalized rational
logarithm, including its exact value zero at -1. The constructed Green
logarithms have the same actual reflection. Continuous real-linear
conjugation commutes with the genuinely summable logarithm series.
Thus the literal source branch, with its original normalization and
both sheet conventions, has exact Schwarz symmetry on the slit plane.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti
open Cantor.Operators
open scoped Topology ComplexConjugate

theorem normalizedNodeLog_conj {x c : ℝ} (hx : 0≤x) (hc : 0≤c) {z : ℂ}
    (hz : z∉realRay 0) : normalizedNodeLog x c (conj z)=conj (normalizedNodeLog x c z) := by
  let L : ℂ→ℂ := normalizedNodeLog x c
  have hL := analyticOnNhd_normalizedNodeLog hx hc
  have hsym : MapsTo (conj : ℂ→ℂ) (realRay 0)ᶜ (realRay 0)ᶜ := by
    intro w hw h
    apply hw
    exact ⟨by simpa only [conj_im,neg_eq_zero] using h.1,by simpa only [conj_re] using h.2⟩
  have hLc : DifferentiableOn ℂ (fun w=>conj (L (conj w))) (realRay 0)ᶜ :=
    differentiableOn_conj_conj_of_symmetric hsym hL.differentiableOn
  have hre (w : ℂ) (hw : w∉realRay 0) : (conj (L (conj w))).re=(L w).re := by
    have hn (a : ℝ) : ‖(a : ℂ)-conj w‖=‖(a : ℂ)-w‖ := by
      simpa only [map_sub,conj_ofReal] using norm_conj ((a : ℂ)-w)
    simp only [L,conj_re,normalizedNodeLog,sub_re,Complex.log_re,hn]
  have hm : (-1 : ℂ)∉realRay 0 := by intro h;have hr:=h.2;norm_num at hr
  have hbase : conj (L (conj (-1)))=L (-1) := by
    simp only [map_neg,map_one,L,normalizedNodeLog_negative_one,map_zero]
  have heq := analytic_eqOn_of_re_eq_and_base_eq (isClosed_realRay 0).isOpen_compl
    isPreconnected_slit_plane hLc hL.differentiableOn hre hm hbase hz
  simpa only [conj_conj] using congrArg (conj : ℂ→ℂ) heq

#print axioms normalizedNodeLog_conj

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem referenceGreenLog_conj {z : ℂ} (hz : z∉realRay 0) :
    d.referenceGreenLog hE hmin hU (conj z)=conj (d.referenceGreenLog hE hmin hU z) := by
  change (∑'j,d.referenceGreenTerm hE hmin hU j (conj z))=
    conj (∑'j,d.referenceGreenTerm hE hmin hU j z)
  have ht (j : ℕ) : d.referenceGreenTerm hE hmin hU j (conj z)=
      conj (d.referenceGreenTerm hE hmin hU j z) := by
    exact d.negativeBaseGreenLog_conj hE hmin hU (d.greenReference hE hmin hU j) _ hz
  simp_rw [ht]
  simpa only using! (Complex.conjCLE.toContinuousLinearMap.map_tsum
    (d.summable_referenceGreenTerm hE hmin hU hz)).symm

theorem nodeGreenLog_conj (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    d.nodeGreenLog hE hmin hU theta (conj z)=conj (d.nodeGreenLog hE hmin hU theta z) := by
  change (∑'j,d.nodeGreenTerm hE hmin hU j theta (conj z))=
    conj (∑'j,d.nodeGreenTerm hE hmin hU j theta z)
  have ht (j : ℕ) : d.nodeGreenTerm hE hmin hU j theta (conj z)=
      conj (d.nodeGreenTerm hE hmin hU j theta z) := by
    have hsign : conj (divisorSheetSign (theta j))=divisorSheetSign (theta j) := by
      by_cases hs : 0≤(theta j).sin <;> simp only [divisorSheetSign,hs,ite_true,ite_false,map_one,map_neg]
    dsimp only [nodeGreenTerm,signedNegativeGreenTerm]
    rw [d.negativeBaseGreenLog_conj hE hmin hU _ _ hz,map_mul,hsign]
  simp_rw [ht]
  simpa only using! (Complex.conjCLE.toContinuousLinearMap.map_tsum
    (d.summable_nodeGreenTerm hE hmin hU theta hz)).symm

theorem greenRationalLog_conj (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    d.greenRationalLog hE hmin hU theta (conj z)=conj (d.greenRationalLog hE hmin hU theta z) := by
  unfold greenRationalLog
  have ht (j : ℕ) : d.greenRationalTerm hE hmin hU j theta (conj z)=
      conj (d.greenRationalTerm hE hmin hU j theta z) := by
    exact normalizedNodeLog_conj
      ((hmin.2 (d.enumeration j).left_mem).trans (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1)
      ((hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le) hz
  simp_rw [ht]
  simpa only using! (Complex.conjCLE.toContinuousLinearMap.map_tsum
    (d.summable_greenRationalTerm hE hmin hU hgap theta hz)).symm

theorem sourceKernelBranch_conj (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    d.sourceKernelBranch hE hmin hU theta (conj z)=conj (d.sourceKernelBranch hE hmin hU theta z) := by
  unfold sourceKernelBranch sourceKernelLog
  rw [d.greenRationalLog_conj hE hmin hU hgap theta hz,d.referenceGreenLog_conj hE hmin hU hz,
    d.nodeGreenLog_conj hE hmin hU theta hz]
  simpa only [map_add,map_div₀,map_ofNat] using!
    (Complex.exp_conj ((d.greenRationalLog hE hmin hU theta z+d.referenceGreenLog hE hmin hU z+
      d.nodeGreenLog hE hmin hU theta z)/2))

#print axioms referenceGreenLog_conj
#print axioms nodeGreenLog_conj
#print axioms greenRationalLog_conj
#print axioms sourceKernelBranch_conj

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
