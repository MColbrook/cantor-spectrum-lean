module

public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.ActualTraceLimit
public import Cantor.InverseSpectral.Realization.UniformFinitePureAC

/-! # Exact trace formula, origin and genuine pure absolute continuity

This continues the conditional inverse assembly: injectivity is explicitly
that of the literal constructed infinite Abel map. The trace formula,
fixed physical flow, all-lower-endpoint origin and actual PVM pure absolute
continuity are derived, rather than supplied as spectral assumptions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Filter Set
open Cantor.MainAssembly Cantor.InverseSpectral.InfiniteAbel Cantor.InverseSpectral.Realization
open scoped Topology BigOperators BoundedContinuousFunction

variable {E : Set ℝ} (d : OriginalCorrectedData E)
variable (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (hinj : Function.Injective (d.originalAbelMap hE hmin hU))
  (hgap : Summable (fun g : ComplementaryGap E => g.width))

include hgap in
theorem summable_originalPhysicalTerm : Summable (d.originalPhysicalTerm hE hmin hU hinj) :=
  (hgap.comp_injective d.enumeration.injective).of_norm_bounded
    (fun j => norm_inverseTraceTerm_le _ _ (d.enumeration j).width_pos.le j)

include hgap in
theorem originalPhysicalPotential_apply (x : ℝ) :
    d.originalPhysicalPotential hE hmin hU hinj x =
      ∑' j, (d.enumeration j).width *
        ((d.originalAbelHomeomorph hE hmin hU hinj).symm
          (productCharacterFlow d.physicalFrequencies x) j).cos := by
  exact (BoundedContinuousFunction.evalCLM ℝ x).map_tsum
    (d.summable_originalPhysicalTerm hE hmin hU hinj hgap)

theorem originalAbelHomeomorph_zero : d.originalAbelHomeomorph hE hmin hU hinj 0 = 0 :=
  actualInfiniteAbelMap_zero hE hmin hU d.enumeration d.original d.labels
    d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one
    d.density d.original_budget

theorem originalAbelHomeomorph_inverse_zero :
    (d.originalAbelHomeomorph hE hmin hU hinj).symm 0 = 0 := by
  apply (d.originalAbelHomeomorph hE hmin hU hinj).injective
  rw [Homeomorph.apply_symm_apply, d.originalAbelHomeomorph_zero hE hmin hU hinj]

include hgap in
theorem originalPhysicalPotential_zero :
    d.originalPhysicalPotential hE hmin hU hinj 0 = ∑' g : ComplementaryGap E, g.width := by
  rw [d.originalPhysicalPotential_apply hE hmin hU hinj hgap, map_zero,
    d.originalAbelHomeomorph_inverse_zero hE hmin hU hinj]
  simp only [Pi.zero_apply, Real.Angle.cos_zero, mul_one]
  exact d.enumeration.tsum_eq (fun g => g.width)

include hgap in
theorem norm_originalPhysicalPotential_eq :
    ‖d.originalPhysicalPotential hE hmin hU hinj‖ = ∑' g : ComplementaryGap E, g.width := by
  apply le_antisymm (d.norm_originalPhysicalPotential_le hE hmin hU hinj hgap)
  rw [← d.originalPhysicalPotential_zero hE hmin hU hinj hgap]
  exact BoundedContinuousFunction.apply_le_norm _ _

include hgap in
theorem pureAC_originalPhysicalPotential :
    Cantor.Operators.HasPurelyAbsolutelyContinuousSpectrum
      (d.originalPhysicalPotential hE hmin hU hinj) :=
  pureAC_of_uniform_finiteTrace_limit
    (fun n => d.corrected (d.corrected_subsequence (n+1)))
    (d.tendsto_correctedPhysicalPotential hE hmin hU hinj hgap)
    (∑' g : ComplementaryGap E, g.width)
    (fun n => d.corrected_budget (d.corrected_subsequence (n+1)))

#print axioms summable_originalPhysicalTerm
#print axioms originalPhysicalPotential_apply
#print axioms originalAbelHomeomorph_zero
#print axioms originalAbelHomeomorph_inverse_zero
#print axioms originalPhysicalPotential_zero
#print axioms norm_originalPhysicalPotential_eq
#print axioms pureAC_originalPhysicalPotential

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
