module

public import Cantor.InverseSpectral.InfiniteAbel.CriticalQuotientNorm
public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.NodeRecovery

/-! # Actual original divisor nodes are determined by their probability

Original physical gaps, genuine compact critical Cauchy zeros and the
summable physical gap budget discharge every hypothesis of the actual
positive-factor node recovery theorem. Endpoint nodes and coincidences
with the reference point are included. Sheet recovery is a separate step.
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

theorem actual_nodes_eq_of_same_divisor_probability
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta psi : Divisors ℕ) (nu : ProbabilityMeasure ℝ)
    (hs : (nu : Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hTheta : ∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (hPsi : ∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode psi j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z) :
    ∀j,gapNode (d.enumeration j).left (d.enumeration j).right (theta j)=
      gapNode (d.enumeration j).left (d.enumeration j).right (psi j) := by
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsProbabilityMeasure (compactCauchyMeasure mu) := ⟨by rw [compactCauchyMeasure_univ];simp⟩
  have hnonzero : compactCauchyMeasure mu≠0 := Measure.measure_univ_pos.mp (by simp)
  have hNodes := nodes_eq_of_supported_cauchy_divisor_products hnonzero
    (compactCauchyMeasure_null_compl (isClosed_compactSpectrum hE hmin).measurableSet mu) hs
    (fun j=>compactified_gap_disjoint hmin (d.enumeration j))
    (pairwise_disjoint_compactified_gaps hmin d.enumeration)
    (fun j=>mem_compactified_gap hmin (d.enumeration j) (d.greenReference_in_gap hE hmin hU j))
    (fun j=>mem_closed_compactified_gap hmin (d.enumeration j)
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)))
    (fun j=>mem_closed_compactified_gap hmin (d.enumeration j)
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (psi j)))
    (d.compactGreenReference_cauchy_zero hE hmin hU hmu)
    (d.summable_compact_divisor_displacements hE hmin hU hgap theta)
    (d.summable_compact_divisor_displacements hE hmin hU hgap psi) hTheta hPsi
  intro j
  exact spectralCompactification_injective _ _ (congrFun hNodes j)

#print axioms actual_nodes_eq_of_same_divisor_probability

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
