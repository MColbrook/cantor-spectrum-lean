module

public import Cantor.InverseSpectral.InfiniteAbel.GreenRationalSeries
public import Cantor.InverseSpectral.InfiniteAbel.GreenReferenceSeries
public import Cantor.InverseSpectral.InfiniteAbel.SignedNegativeGreenSeries

/-! # The actual branch of the source divisor kernel

This is Yuditskii (2010), equation (1.7), on the plane cut along the
nonnegative physical ray. Squaring gives the exact normalized rational
factor times the actual Green-critical product times the signed node
Green product. All three are genuinely normally convergent. This source
formula is not being declared a reproducing kernel: continuation, its
character, Hardy membership and evaluation remain separate obligations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def nodeGreenTerm (j : ℕ) (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  signedNegativeGreenTerm d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.density j theta z

def nodeGreenLog (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  signedNegativeGreenLog d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.density theta z

def sourceKernelTerm (j : ℕ) (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  (d.greenRationalTerm hE hmin hU j theta z+d.referenceGreenTerm hE hmin hU j z+
    d.nodeGreenTerm hE hmin hU j theta z)/2

def sourceKernelLog (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  (d.greenRationalLog hE hmin hU theta z+d.referenceGreenLog hE hmin hU z+
    d.nodeGreenLog hE hmin hU theta z)/2

def sourceKernelBranch (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  Complex.exp (d.sourceKernelLog hE hmin hU theta z)

theorem summable_nodeGreenTerm (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    Summable (fun j=>d.nodeGreenTerm hE hmin hU j theta z) :=
  summable_signedNegativeGreenTerm d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density d.original_budget
    d.original_subsequence_strictMono d.critical_convergence theta hz

theorem analyticOnNhd_nodeGreenLog (theta : Divisors ℕ) :
    AnalyticOnNhd ℂ (d.nodeGreenLog hE hmin hU theta) (realRay 0)ᶜ :=
  analyticOnNhd_signedNegativeGreenLog d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density d.original_budget
    d.original_subsequence_strictMono d.critical_convergence theta

theorem hasSum_sourceKernelTerm (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    HasSum (fun j=>d.sourceKernelTerm hE hmin hU j theta z)
      (d.sourceKernelLog hE hmin hU theta z) := by
  have hr := (d.summable_greenRationalTerm hE hmin hU hgap theta hz).hasSum
  have hc := (d.summable_referenceGreenTerm hE hmin hU hz).hasSum
  have hx := (d.summable_nodeGreenTerm hE hmin hU theta hz).hasSum
  exact ((hr.add hc).add hx).div_const 2

theorem analyticOnNhd_sourceKernelBranch (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) :
    AnalyticOnNhd ℂ (d.sourceKernelBranch hE hmin hU theta) (realRay 0)ᶜ := by
  intro z hz
  have hr := (d.analyticOnNhd_greenRationalLog hE hmin hU hgap theta) z hz
  have hc := (d.analyticOnNhd_referenceGreenLog hE hmin hU) z hz
  have hx := (d.analyticOnNhd_nodeGreenLog hE hmin hU theta) z hz
  have hL : AnalyticAt ℂ (d.sourceKernelLog hE hmin hU theta) z :=
    ((hr.add hc).add hx).div_const
  exact hL.cexp

theorem sourceKernelBranch_ne_zero (theta : Divisors ℕ) (z : ℂ) :
    d.sourceKernelBranch hE hmin hU theta z≠0 := Complex.exp_ne_zero _

theorem sourceKernelBranch_sq (theta : Divisors ℕ) (z : ℂ) :
    d.sourceKernelBranch hE hmin hU theta z^2=
      d.greenRationalProduct hE hmin hU theta z*d.referenceGreenProduct hE hmin hU z*
        Complex.exp (d.nodeGreenLog hE hmin hU theta z) := by
  unfold sourceKernelBranch sourceKernelLog greenRationalProduct referenceGreenProduct
  rw [← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem hasProd_sourceKernelBranch (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    HasProd (fun j=>Complex.exp (d.sourceKernelTerm hE hmin hU j theta z))
      (d.sourceKernelBranch hE hmin hU theta z) := by
  have ht := (Complex.continuous_exp.tendsto (d.sourceKernelLog hE hmin hU theta z)).comp
    (d.hasSum_sourceKernelTerm hE hmin hU hgap theta hz)
  unfold HasProd sourceKernelBranch
  convert! ht using 1
  funext S
  exact (Complex.exp_sum S (fun j=>d.sourceKernelTerm hE hmin hU j theta z)).symm

#print axioms summable_nodeGreenTerm
#print axioms analyticOnNhd_nodeGreenLog
#print axioms hasSum_sourceKernelTerm
#print axioms analyticOnNhd_sourceKernelBranch
#print axioms sourceKernelBranch_ne_zero
#print axioms sourceKernelBranch_sq
#print axioms hasProd_sourceKernelBranch

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
