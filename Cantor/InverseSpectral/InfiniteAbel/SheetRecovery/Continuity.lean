module

public import Cantor.InverseSpectral.InfiniteAbel.SheetRecovery.LogSeries

/-! # Actual continuity of the limiting source modulus through every gap

Uniform summability gives a continuous logarithmic tail, whose actual
exponential product is multiplied by the retained own-gap factor.
Uniqueness of the genuine finite-product limits identifies this local
formula with the literal sourceSquareLimit, including its zeros.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter Set
open scoped Topology BigOperators

theorem hasProd_exp_except_one {f L : ℕ→ℝ} (k : ℕ)
    (hL : Summable L) (hLk : L k=0) (heq : ∀j,j≠k → f j=Real.exp (L j)) :
    HasProd f (f k*Real.exp (∑'j,L j)) := by
  classical
  have hp : HasProd (fun j => Real.exp (L j)) (Real.exp (∑'j,L j)) := by
    unfold HasProd
    convert! (Real.continuous_exp.tendsto (∑'j,L j)).comp hL.hasSum using 1
    funext S
    exact (Real.exp_sum S L).symm
  have h := (hasProd_ite_eq k (f k)).mul hp
  apply h.congr_fun
  intro j
  by_cases hj : j=k
  · subst j;simp only [ite_true,hLk,Real.exp_zero,mul_one]
  · simp only [if_neg hj,one_mul,heq j hj]

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def sourceSingleSquare (theta : Divisors ℕ) (j : ℕ) (z : ℂ) : ℝ :=
  kernelFactorSquare E d.original (d.greenReference hE hmin hU j)
    (gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
    (decide (0≤(theta j).sin)) z

def sourceGapFactorLog (theta : Divisors ℕ) (k j : ℕ) (z : ℂ) : ℝ :=
  d.sheetOtherFactorLog (d.greenReference hE hmin hU)
    (fun j => gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
    (fun j => decide (0≤(theta j).sin)) k j z

include hE hmin hU

theorem continuous_sourceSingleSquare (theta : Divisors ℕ) (j : ℕ) :
    Continuous (d.sourceSingleSquare hE hmin hU theta j) := by
  exact continuous_kernelFactorSquare d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density
    (fun h => (d.enumeration j).not_mem (d.greenReference_in_gap hE hmin hU j) h.2) _

theorem sourceSquareLimit_gap_factorization
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta : Divisors ℕ) (k : ℕ) {y : ℝ} (hy : y∈(d.enumeration k).carrier) :
    ∃P : ℝ,0<P ∧ d.sourceSquareLimit hE hmin hU theta (y:ℂ)=
      d.sourceSingleSquare hE hmin hU theta k (y:ℂ)*P := by
  obtain ⟨L,hL,hLk,heq⟩ := d.exists_summable_gap_factor_logs hE hmin hU hgap k hy
    (d.greenReference hE hmin hU)
    (fun j => gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
    (fun j => decide (0≤(theta j).sin))
    (fun j => Ioo_subset_Icc_self (d.greenReference_in_gap hE hmin hU j))
    (fun j => gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j))
  have hp := hasProd_exp_except_one (f:=fun j => d.sourceSingleSquare hE hmin hU theta j (y:ℂ)) k hL hLk heq
  have hpseq : Tendsto (fun n => d.sourceFiniteSquare hE hmin hU n theta (y:ℂ)) atTop
      (𝓝 (d.sourceSingleSquare hE hmin hU theta k (y:ℂ)*Real.exp (∑'j,L j))) := by
    simpa only [sourceSingleSquare,sourceFiniteSquare,finiteKernelSquare] using hp.tendsto_prod_nat
  have hyO : (y:ℂ)∈(realCarrier E)ᶜ := fun h => (d.enumeration k).not_mem hy h.2
  exact ⟨Real.exp (∑'j,L j),Real.exp_pos _,tendsto_nhds_unique
    (d.tendsto_sourceFiniteSquare_on_resolvent hE hmin hU hgap theta hyO) hpseq⟩

theorem continuousAt_sourceSquareLimit_in_gap
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta : Divisors ℕ) (k : ℕ) {y : ℝ} (hy : y∈(d.enumeration k).carrier) :
    ContinuousAt (d.sourceSquareLimit hE hmin hU theta) (y:ℂ) := by
  obtain ⟨r,hr,hS,B,hB,hC,hbound,heq⟩ := d.exists_uniform_sheet_gap_log_series hE hmin hU hgap k hy
    (d.greenReference hE hmin hU)
    (fun j => gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
    (fun j => decide (0≤(theta j).sin))
    (fun j => Ioo_subset_Icc_self (d.greenReference_in_gap hE hmin hU j))
    (fun j => gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j))
  have hsumC : ContinuousOn (fun z => ∑'j,d.sourceGapFactorLog hE hmin hU theta k j z) (closedBall (y:ℂ) r) :=
    continuousOn_tsum hC hB hbound
  let V : ℂ→ℝ := fun z => d.sourceSingleSquare hE hmin hU theta k z*
    Real.exp (∑'j,d.sourceGapFactorLog hE hmin hU theta k j z)
  have hVc : ContinuousOn V (closedBall (y:ℂ) r) :=
    (d.continuous_sourceSingleSquare hE hmin hU theta k).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hsumC)
  have hlocal (z : ℂ) (hz : z∈closedBall (y:ℂ) r) :
      d.sourceSquareLimit hE hmin hU theta z=V z := by
    have hs : Summable (fun j => d.sourceGapFactorLog hE hmin hU theta k j z) :=
      hB.of_norm_bounded (fun j => hbound j z hz)
    have hzero : d.sourceGapFactorLog hE hmin hU theta k k z=0 := by
      simp only [sourceGapFactorLog,sheetOtherFactorLog,ite_true]
    have hp := hasProd_exp_except_one (f:=fun j => d.sourceSingleSquare hE hmin hU theta j z) k hs hzero
      (fun j hj => heq j hj z hz)
    have hpseq : Tendsto (fun n => d.sourceFiniteSquare hE hmin hU n theta z) atTop (𝓝 (V z)) := by
      simpa only [V,sourceSingleSquare,sourceFiniteSquare,finiteKernelSquare] using hp.tendsto_prod_nat
    exact tendsto_nhds_unique (d.tendsto_sourceFiniteSquare_on_resolvent hE hmin hU hgap theta (hS hz)) hpseq
  have hcenter : (y:ℂ)∈closedBall (y:ℂ) r := mem_closedBall_self hr.le
  change Tendsto (d.sourceSquareLimit hE hmin hU theta) (𝓝 (y:ℂ))
    (𝓝 (d.sourceSquareLimit hE hmin hU theta (y:ℂ)))
  rw [hlocal (y:ℂ) hcenter]
  apply (hVc.continuousAt (closedBall_mem_nhds _ hr)).tendsto.congr'
  filter_upwards [closedBall_mem_nhds (y:ℂ) hr] with z hz
  exact (hlocal z hz).symm

theorem continuousAt_sourceSquareLimit
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∈(realCarrier E)ᶜ) :
    ContinuousAt (d.sourceSquareLimit hE hmin hU theta) z := by
  by_cases hcut : z∉realRay 0
  · have hc := (d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap theta z hcut).continuousAt.norm.pow 2
    change Tendsto (d.sourceSquareLimit hE hmin hU theta) (𝓝 z)
      (𝓝 (d.sourceSquareLimit hE hmin hU theta z))
    rw [d.sourceSquareLimit_eq_slit hE hmin hU theta hcut]
    apply hc.tendsto.congr'
    filter_upwards [(isClosed_realRay 0).isOpen_compl.mem_nhds hcut] with w hw
    exact (d.sourceSquareLimit_eq_slit hE hmin hU theta hw).symm
  · have hRay : z∈realRay 0 := not_not.mp hcut
    have hreal : (z.re:ℂ)=z := Complex.ext (by simp) (by simpa using hRay.1.symm)
    have hnot : z.re∉E := fun h => hz ⟨hRay.1,h⟩
    obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hRay.2 hnot
    obtain ⟨k,rfl⟩ := d.enumeration.surjective g
    rw [←hreal]
    exact d.continuousAt_sourceSquareLimit_in_gap hE hmin hU hgap theta k hg

theorem continuousOn_sourceSquareLimit
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta : Divisors ℕ) :
    ContinuousOn (d.sourceSquareLimit hE hmin hU theta) (realCarrier E)ᶜ :=
  fun z hz => (d.continuousAt_sourceSquareLimit hE hmin hU hgap theta hz).continuousWithinAt

#print axioms Cantor.InverseSpectral.InfiniteAbel.hasProd_exp_except_one
#print axioms continuous_sourceSingleSquare
#print axioms sourceSquareLimit_gap_factorization
#print axioms continuousAt_sourceSquareLimit_in_gap
#print axioms continuousAt_sourceSquareLimit
#print axioms continuousOn_sourceSquareLimit

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
