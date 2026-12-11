module

public import Cantor.InverseSpectral.InfiniteAbel.NormalizedNodeLog
public import Cantor.InverseSpectral.InfiniteAbel.ActualGreenReferenceData
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # The actual rational divisor product with the source normalization

The nodes and genuine Green critical points lie in the same actual physical gap.
Consequently their distance is at most that gap's width. The paper's
summable gap lengths and the checked logarithm bound give actual normal
convergence, uniformly over every divisor angle and every slit-plane
compact set. Every finite and infinite factor is normalized to one at
physical -1. No Hardy, character or evaluation theorem is asserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E) (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def greenRationalTerm (j : ℕ) (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  normalizedNodeLog (gapNode (d.enumeration j).left (d.enumeration j).right (theta j)) (d.greenReference hE hmin hU j) z

def greenRationalLog (theta : Divisors ℕ) (z : ℂ) : ℂ := ∑' j, d.greenRationalTerm hE hmin hU j theta z

theorem exists_uniform_greenRational_majorant     (hgap : Summable (fun g : ComplementaryGap E => g.width))
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ (realRay 0)ᶜ) :
    ∃ m : ℕ → ℝ, Summable m ∧ (∀ j, 0 ≤ m j) ∧
      ∀ j : ℕ, ∀ theta : Divisors ℕ, ∀ z ∈ K, ‖d.greenRationalTerm hE hmin hU j theta z‖ ≤ m j := by
  obtain ⟨C, hC, hb⟩ := exists_compact_normalizedNodeLog_bound hK hsub
  have hs : Summable (fun j : ℕ => (d.enumeration j).width) := hgap.comp_injective d.enumeration.injective
  refine ⟨fun j => C*(d.enumeration j).width, hs.mul_left C,
    fun j => mul_nonneg hC (d.enumeration j).width_pos.le, fun j theta z hz => ?_⟩
  have hx := gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)
  have hc := d.greenReference_in_gap hE hmin hU j
  have hx0 : 0 ≤ gapNode (d.enumeration j).left (d.enumeration j).right (theta j) :=
    (hmin.2 (d.enumeration j).left_mem).trans hx.1
  have hc0 : 0 ≤ d.greenReference hE hmin hU j := (hmin.2 (d.enumeration j).left_mem).trans hc.1.le
  have hd : |gapNode (d.enumeration j).left (d.enumeration j).right (theta j)-d.greenReference hE hmin hU j| ≤
      (d.enumeration j).width := by
    rw [abs_le]
    dsimp only [ComplementaryGap.width]
    constructor <;> linarith [hx.1, hx.2, hc.1, hc.2]
  exact (hb _ _ hx0 hc0 z hz).trans (mul_le_mul_of_nonneg_left hd hC)

theorem summable_greenRationalTerm     (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z ∉ realRay 0) :
    Summable (fun j => d.greenRationalTerm hE hmin hU j theta z) := by
  obtain ⟨m, hm, _, hb⟩ := d.exists_uniform_greenRational_majorant hE hmin hU hgap
    (isCompact_singleton : IsCompact ({z} : Set ℂ)) (by intro w hw; exact hw ▸ hz)
  exact hm.of_norm_bounded (fun j => hb j theta z (by simp))

theorem hasSumUniformlyOn_greenRationalLog     (hgap : Summable (fun g : ComplementaryGap E => g.width))
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ (realRay 0)ᶜ) :
    HasSumUniformlyOn (fun j (p : Divisors ℕ × ℂ) => d.greenRationalTerm hE hmin hU j p.1 p.2)
      (fun p => d.greenRationalLog hE hmin hU p.1 p.2) (univ ×ˢ K) := by
  obtain ⟨m, hm, _, hb⟩ := d.exists_uniform_greenRational_majorant hE hmin hU hgap hK hsub
  exact HasSumUniformlyOn.of_norm_le_summable hm (fun j p hp => hb j p.1 p.2 hp.2)

theorem analyticOnNhd_greenRationalLog     (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta : Divisors ℕ) :
    AnalyticOnNhd ℂ (d.greenRationalLog hE hmin hU theta) (realRay 0)ᶜ := by
  have ho : IsOpen (realRay 0)ᶜ := (isClosed_realRay 0).isOpen_compl
  have hterm (j : ℕ) : DifferentiableOn ℂ (d.greenRationalTerm hE hmin hU j theta) (realRay 0)ᶜ :=
    (analyticOnNhd_normalizedNodeLog
      ((hmin.2 (d.enumeration j).left_mem).trans (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1)
      ((hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le)).differentiableOn
  have hconv : TendstoLocallyUniformlyOn (fun S : Finset ℕ => fun z => ∑ j ∈ S, d.greenRationalTerm hE hmin hU j theta z)
      (d.greenRationalLog hE hmin hU theta) atTop (realRay 0)ᶜ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact ho]
    intro K hsub hK
    obtain ⟨m, hm, _, hb⟩ := d.exists_uniform_greenRational_majorant hE hmin hU hgap hK hsub
    exact tendstoUniformlyOn_tsum hm (fun j z hz => hb j theta z hz)
  exact (hconv.differentiableOn (Eventually.of_forall
    (fun S : Finset ℕ => DifferentiableOn.fun_sum (fun j _ => hterm j))) ho).analyticOnNhd ho

theorem greenRationalLog_negative_one (theta : Divisors ℕ) : d.greenRationalLog hE hmin hU theta (-1) = 0 := by
  simp only [greenRationalLog, greenRationalTerm, normalizedNodeLog_negative_one, tsum_zero]

def greenRationalProduct (theta : Divisors ℕ) (z : ℂ) : ℂ := Complex.exp (d.greenRationalLog hE hmin hU theta z)

theorem hasProd_greenRationalProduct     (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z ∉ realRay 0) :
    HasProd (fun j => Complex.exp (d.greenRationalTerm hE hmin hU j theta z)) (d.greenRationalProduct hE hmin hU theta z) := by
  have hsum := d.summable_greenRationalTerm hE hmin hU hgap theta hz
  have ht := (Complex.continuous_exp.tendsto (∑' j, d.greenRationalTerm hE hmin hU j theta z)).comp hsum.hasSum
  unfold HasProd greenRationalProduct
  convert! ht using 1
  funext S
  exact (Complex.exp_sum S (fun j => d.greenRationalTerm hE hmin hU j theta z)).symm

theorem greenRationalProduct_negative_one (theta : Divisors ℕ) : d.greenRationalProduct hE hmin hU theta (-1) = 1 := by
  rw [greenRationalProduct, d.greenRationalLog_negative_one hE hmin hU, Complex.exp_zero]

#print axioms exists_uniform_greenRational_majorant
#print axioms summable_greenRationalTerm
#print axioms hasSumUniformlyOn_greenRationalLog
#print axioms analyticOnNhd_greenRationalLog
#print axioms greenRationalLog_negative_one
#print axioms hasProd_greenRationalProduct
#print axioms greenRationalProduct_negative_one

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
