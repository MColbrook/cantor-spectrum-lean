module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationBoundary.RealPairingRecovery
public import Cantor.InverseSpectral.InfiniteAbel.EvaluationBoundaryDivisorRecovery
public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.ActualInverse

/-! # The actual original infinite Abel map is injective and a homeomorphism

The original-only harmonic measure and actual two-divisor boundary
witnesses are constructed. Equal literal Abel characters give the two
genuine direct-Cauchy real pairings. Actual Hilbert normalization
determines the boundary classes, and the proved measure/node/sheet
recovery determines the complete divisor. Thus no injectivity, DCT,
kernel-evaluation or inverse-continuity hypothesis is left here.
The previously proved surjectivity and compactness then give the actual
homeomorphism and uniform convergence of the corrected inverses.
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

theorem injective_originalAbelMap
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) :
    Function.Injective (d.originalAbelMap hE hmin hU) := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  obtain ⟨mu,hmu⟩ := exists_actual_homogeneous_harmonic_measure hE hmin hU d.densityConstant_pos d.density
  intro theta psi heq
  obtain ⟨b⟩ := d.exists_actual_evaluation_boundary_data hE hmin hU hmu hgap theta psi
  obtain ⟨c⟩ := d.exists_actual_evaluation_boundary_data hE hmin hU hmu hgap psi theta
  obtain ⟨hbase,hclass,hcross⟩ := EvaluationBoundaryData.equal_bases_and_boundary_classes d hE hmin hU hmu hgap b c heq
  exact d.divisors_eq_of_equal_evaluation_boundary_classes hE hmin hU hmu hgap theta psi b c hbase hclass hcross

def actualOriginalAbelHomeomorph (hgap : Summable (fun g : ComplementaryGap E=>g.width)) :
    Divisors ℕ ≃ₜ (ℕ→AddCircle (1 : ℝ)) :=
  d.originalAbelHomeomorph hE hmin hU (d.injective_originalAbelMap hE hmin hU hgap)

theorem actualOriginalAbelHomeomorph_apply
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta : Divisors ℕ) :
    d.actualOriginalAbelHomeomorph hE hmin hU hgap theta=d.originalAbelMap hE hmin hU theta := rfl

theorem tendstoUniformly_actual_corrected_abel_inverses
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) :
    TendstoUniformly (fun n t=>(d.correctedAbelHomeomorph n).symm t)
      (d.actualOriginalAbelHomeomorph hE hmin hU hgap).symm atTop :=
  d.tendstoUniformly_correctedAbelHomeomorph_inverse hE hmin hU (d.injective_originalAbelMap hE hmin hU hgap)

#print axioms injective_originalAbelMap
#print axioms actualOriginalAbelHomeomorph
#print axioms actualOriginalAbelHomeomorph_apply
#print axioms tendstoUniformly_actual_corrected_abel_inverses

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
