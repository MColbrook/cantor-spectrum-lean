module

public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit.GapTail
public import Cantor.InverseSpectral.InfiniteAbel.ActualFiniteKernel

/-! # Actual finite source moduli converge on the whole resolvent domain

The slit-plane limit is the already constructed holomorphic product.
At a real point of any original gap the separately proved absolute tail
convergence leaves its own factor untouched, so zeros cause no division.
These are actual limits of the globally regularized finite moduli.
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

def sourceSquareLimit (theta : Divisors ℕ) (z : ℂ) : ℝ :=
  if z∉realRay 0 then ‖d.sourceKernelBranch hE hmin hU theta z‖^2 else
    ∏'j,kernelFactorSquare E d.original (d.greenReference hE hmin hU j)
      (gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
      (decide (0≤(theta j).sin)) z

theorem tendsto_sourceFiniteSquare_on_resolvent
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∈(realCarrier E)ᶜ) :
    Tendsto (fun n=>d.sourceFiniteSquare hE hmin hU n theta z) atTop
      (𝓝 (d.sourceSquareLimit hE hmin hU theta z)) := by
  classical
  by_cases hcut : z∉realRay 0
  · simpa only [sourceSquareLimit,if_pos hcut] using
      d.tendsto_sourceFiniteSquare_on_slit hE hmin hU hgap theta hcut
  · have hRay : z∈realRay 0 := not_not.mp hcut
    have hreal : (z.re : ℂ)=z := Complex.ext (by simp) (by simpa using hRay.1.symm)
    have hnot : z.re∉E := fun h=>hz ⟨hRay.1,h⟩
    obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hRay.2 hnot
    obtain ⟨k,rfl⟩ := d.enumeration.surjective g
    have hp := d.multipliable_kernelFactorSquare_in_gap hE hmin hU hgap k hg
      (d.greenReference hE hmin hU)
      (fun j=>gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
      (fun j=>decide (0≤(theta j).sin))
      (fun j=>Ioo_subset_Icc_self (d.greenReference_in_gap hE hmin hU j))
      (fun j=>gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j))
    have ht := hp.hasProd.tendsto_prod_nat
    rw [hreal] at ht
    simpa only [sourceSquareLimit,if_neg hcut,sourceFiniteSquare,finiteKernelSquare] using ht

theorem sourceSquareLimit_nonneg
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∈(realCarrier E)ᶜ) :
    0≤d.sourceSquareLimit hE hmin hU theta z := by
  exact isClosed_Ici.mem_of_tendsto
    (d.tendsto_sourceFiniteSquare_on_resolvent hE hmin hU hgap theta hz)
    (Eventually.of_forall (fun n=>d.sourceFiniteSquare_nonneg hE hmin hU n theta z))

theorem sourceSquareLimit_eq_slit (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    d.sourceSquareLimit hE hmin hU theta z=‖d.sourceKernelBranch hE hmin hU theta z‖^2 := by
  simp only [sourceSquareLimit,if_pos hz]

#print axioms tendsto_sourceFiniteSquare_on_resolvent
#print axioms sourceSquareLimit_nonneg
#print axioms sourceSquareLimit_eq_slit

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
