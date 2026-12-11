module

public import Cantor.InverseSpectral.InfiniteAbel.CompactGapFamily
public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.FiniteDensity

/-! # Actual continuous nonnegative compact carrier weights

Each reference is in a true open complementary gap, so its denominator
never vanishes on the compact carrier. Its continuous rational weight
is nonnegative at every carrier point, including endpoints and the
compactification point zero. Finite products agree literally with the
checked finite probability-density weight.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def compactGreenReference (j : ℕ) : ℝ := spectralCompactification (d.greenReference hE hmin hU j)

def compactDivisorNode (theta : Divisors ℕ) (j : ℕ) : ℝ :=
  spectralCompactification (gapNode (d.enumeration j).left (d.enumeration j).right (theta j))

theorem compactGreenReference_not_mem (j : ℕ) : d.compactGreenReference hE hmin hU j∉compactSpectrum E := by
  intro h
  exact Set.disjoint_left.mp (compactified_gap_disjoint hmin (d.enumeration j)) h
    (mem_compactified_gap hmin (d.enumeration j) (d.greenReference_in_gap hE hmin hU j))

def compactBoundaryFactor (j : ℕ) (theta : Divisors ℕ) : C(compactSpectrum E,ℝ) :=
  ⟨fun t=>(t.val-d.compactDivisorNode theta j)/(t.val-d.compactGreenReference hE hmin hU j),
    (continuous_subtype_val.sub continuous_const).div (continuous_subtype_val.sub continuous_const)
      (fun t=>sub_ne_zero.mpr (fun heq=>d.compactGreenReference_not_mem hE hmin hU j (heq ▸ t.property)))⟩

theorem compactBoundaryFactor_nonneg (j : ℕ) (theta : Divisors ℕ) (t : compactSpectrum E) :
    0≤d.compactBoundaryFactor hE hmin hU j theta t := by
  let a := spectralCompactification (d.enumeration j).right
  let b := spectralCompactification (d.enumeration j).left
  have hc : d.compactGreenReference hE hmin hU j∈Ioo a b :=
    mem_compactified_gap hmin (d.enumeration j) (d.greenReference_in_gap hE hmin hU j)
  have hx : d.compactDivisorNode theta j∈Icc a b :=
    mem_closed_compactified_gap hmin (d.enumeration j) (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j))
  have ht : t.val∉Ioo a b := Set.disjoint_left.mp (compactified_gap_disjoint hmin (d.enumeration j)) t.property
  change 0≤(t.val-d.compactDivisorNode theta j)/(t.val-d.compactGreenReference hE hmin hU j)
  by_cases hleft : t.val≤a
  · exact div_nonneg_iff.mpr (Or.inr ⟨by linarith [hx.1],by linarith [hc.1]⟩)
  · have hright : b≤t.val := le_of_not_gt (fun h=>ht ⟨lt_of_not_ge hleft,h⟩)
    exact div_nonneg (by linarith [hx.2]) (by linarith [hc.2])

def compactBoundaryWeight (n : ℕ) (theta : Divisors ℕ) : C(compactSpectrum E,ℝ) :=
  ∏j∈Finset.range n,d.compactBoundaryFactor hE hmin hU j theta

theorem compactBoundaryWeight_apply (n : ℕ) (theta : Divisors ℕ) (t : compactSpectrum E) :
    d.compactBoundaryWeight hE hmin hU n theta t=
      finiteGapDivisorWeight (d.compactGreenReference hE hmin hU) (d.compactDivisorNode theta) n t.val := by
  simp [compactBoundaryWeight,compactBoundaryFactor,finiteGapDivisorWeight,gapDivisorWeight]

theorem compactBoundaryWeight_nonneg (n : ℕ) (theta : Divisors ℕ) (t : compactSpectrum E) :
    0≤d.compactBoundaryWeight hE hmin hU n theta t := by
  change 0≤(∏j∈Finset.range n,d.compactBoundaryFactor hE hmin hU j theta) t
  simp only [ContinuousMap.prod_apply]
  exact Finset.prod_nonneg (fun j _=>d.compactBoundaryFactor_nonneg hE hmin hU j theta t)

#print axioms compactGreenReference_not_mem
#print axioms compactBoundaryFactor_nonneg
#print axioms compactBoundaryWeight_apply
#print axioms compactBoundaryWeight_nonneg

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
