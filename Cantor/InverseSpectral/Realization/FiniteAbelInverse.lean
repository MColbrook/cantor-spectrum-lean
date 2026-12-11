module

public import Cantor.InverseSpectral.Realization.AbelPeriodicity
public import Cantor.InverseSpectral.Realization.AbelGlobalInverse
public import Mathlib.Analysis.Convex.Contractible

/-! # Constructed finite-gap real Abel inversion

The actual primitive map has bounded error relative to its invertible period
slope. Its proved local homeomorphism property therefore yields a global
homeomorphism. The inverse is constructed here, with no Jacobi-inversion
existence hypothesis.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Real

variable {N : ℕ} (D : FiniteGapData N)

def abelSlopeMatrix : Matrix (Fin N) (Fin N) ℝ :=
  (2*Real.pi)⁻¹ • D.periodMatrix

theorem abelSlopeMatrix_det_pos : 0<D.abelSlopeMatrix.det := by
  rw [abelSlopeMatrix, Matrix.det_smul]
  exact mul_pos (pow_pos (by positivity) _) D.periodMatrix_det_pos

def abelSlopeEquiv : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  (D.abelSlopeMatrix.toLinearEquiv'
    (Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr D.abelSlopeMatrix_det_pos.ne'))).toContinuousLinearEquiv

theorem abelSlopeEquiv_apply (theta : Fin N → ℝ) (i : Fin N) :
    D.abelSlopeEquiv theta i = ∑ j : Fin N, (D.periodMatrix i j/(2*Real.pi))*theta j := by
  change (D.abelSlopeMatrix.mulVec theta) i = _
  simp [abelSlopeMatrix, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]

theorem exists_bound_abelMap_sub_slope :
    ∃ B : ℝ, 0≤B ∧ ∀ theta : Fin N → ℝ, ‖D.abelMap theta-D.abelSlopeEquiv theta‖≤B := by
  classical
  choose B hB0 hB using D.exists_bound_abel_primitive
  have htotal : 0≤∑ i : Fin N, ∑ j : Fin N, B i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hB0 i j))
  refine ⟨∑ i : Fin N, ∑ j : Fin N, B i j,htotal,fun theta => ?_⟩
  apply (pi_norm_le_iff_of_nonneg htotal).mpr
  intro i
  change ‖D.abelMap theta i-D.abelSlopeEquiv theta i‖≤_
  rw [abelMap, D.abelSlopeEquiv_apply, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin N, ‖(∫ s in (0 : ℝ)..theta j, D.momentDensity i j s)-
        (D.periodMatrix i j/(2*Real.pi))*theta j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin N, B i j := Finset.sum_le_sum (fun j _ => hB i j (theta j))
    _ ≤ ∑ k : Fin N, ∑ j : Fin N, B k j :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => hB0 k j)) (Finset.mem_univ i)

/-- Genuine global finite real Abel inverse constructed from the finite gap
endpoints, their actual branch weights, and their actual integral periods. -/
def abelHomeomorph : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) :=
  abelHomeomorphOfBoundedDisplacement D.abelSlopeEquiv.toHomeomorph D.abelMap
    D.isLocalHomeomorph_abelMap (D.exists_bound_abelMap_sub_slope.choose)
    D.exists_bound_abelMap_sub_slope.choose_spec.2

@[simp] theorem abelHomeomorph_apply (theta : Fin N → ℝ) :
    D.abelHomeomorph theta = D.abelMap theta := rfl

@[simp] theorem abelMap_inverse (x : Fin N → ℝ) :
    D.abelMap (D.abelHomeomorph.symm x)=x :=
  D.abelHomeomorph.apply_symm_apply x

@[simp] theorem inverse_abelMap (theta : Fin N → ℝ) :
    D.abelHomeomorph.symm (D.abelMap theta)=theta :=
  D.abelHomeomorph.symm_apply_apply theta

#print axioms abelSlopeMatrix_det_pos
#print axioms abelSlopeEquiv_apply
#print axioms exists_bound_abelMap_sub_slope
#print axioms abelHomeomorph
#print axioms abelHomeomorph_apply
#print axioms abelMap_inverse
#print axioms inverse_abelMap

end Cantor.InverseSpectral.Realization.FiniteGapData
