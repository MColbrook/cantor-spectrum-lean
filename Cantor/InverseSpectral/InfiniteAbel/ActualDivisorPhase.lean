module

public import Cantor.InverseSpectral.InfiniteAbel.CompactBoundaryWeights
public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.PhaseFatou

/-! # The literal actual divisor product has nonnegative boundary direction

Every hypothesis of the signed-interval phase theorem is discharged by
the actual reciprocal gap family. Both critical references and divisor
nodes lie in [0,1]; no phase or boundary-value assumption is added.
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

theorem actual_compact_divisor_unit_phase (theta : Divisors ℕ) :
    ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ=>
        (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))/
        (‖∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ))‖ : ℂ))
        (𝓝[upperNontangentialCone t aperture] (t : ℂ)) (𝓝 1) := by
  have hc0 (j : ℕ) : 0≤d.greenReference hE hmin hU j :=
    (hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le
  have hx0 (j : ℕ) : 0≤gapNode (d.enumeration j).left (d.enumeration j).right (theta j) :=
    (hmin.2 (d.enumeration j).left_mem).trans (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1
  exact ae_divisor_product_unit_phase_upper_nt (isClosed_compactSpectrum hE hmin).measurableSet
    (fun j=>compactified_gap_disjoint hmin (d.enumeration j))
    (pairwise_disjoint_compactified_gaps hmin d.enumeration)
    (fun j=>mem_compactified_gap hmin (d.enumeration j) (d.greenReference_in_gap hE hmin hU j))
    (fun j=>mem_closed_compactified_gap hmin (d.enumeration j)
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)))
    (fun j=>⟨(spectralCompactification_pos (hc0 j)).le,spectralCompactification_le_one (hc0 j)⟩)
    (fun j=>⟨(spectralCompactification_pos (hx0 j)).le,spectralCompactification_le_one (hx0 j)⟩)

#print axioms actual_compact_divisor_unit_phase

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
