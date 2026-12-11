module

public import Cantor.InverseSpectral.Realization.FiniteGapData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.IsLocalHomeomorph

/-! # The actual real finite-gap Abel map and its local inverse

The map is a sum of the actual weighted moment primitives, with the branch
weights already constructed from the finite gaps. Its strict derivative is
the actual weighted Vandermonde matrix. The determinant positivity proved
from the gap order makes the derivative invertible at every divisor.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Real

variable {N : ℕ} (D : FiniteGapData N)

def momentDensity (i j : Fin N) (theta : ℝ) : ℝ :=
  D.node j theta^(i : ℕ)*D.branchWeight j theta

theorem continuous_momentDensity (i j : Fin N) : Continuous (D.momentDensity i j) :=
  (D.continuous_node j).pow (i : ℕ) |>.mul (D.continuous_branchWeight j)

def abelMap (theta : Fin N → ℝ) : Fin N → ℝ := fun i =>
  ∑ j : Fin N, ∫ s in (0 : ℝ)..theta j, D.momentDensity i j s

def abelJacobian (theta : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => D.momentDensity i j (theta j)

theorem abelJacobian_det_pos (theta : Fin N → ℝ) : 0<(D.abelJacobian theta).det :=
  det_weighted_vandermonde_pos (D.nodes_strictMono theta) (fun j => D.branchWeight_pos j (theta j))

def abelDifferential (theta : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin N,
    ((1 : ℝ →L[ℝ] ℝ).smulRight (D.momentDensity i j (theta j))).comp (ContinuousLinearMap.proj j)

theorem hasStrictFDerivAt_abelMap (theta : Fin N → ℝ) :
    HasStrictFDerivAt D.abelMap (D.abelDifferential theta) theta := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  apply HasStrictFDerivAt.fun_sum
  intro j _
  exact ((D.continuous_momentDensity i j).integral_hasStrictDerivAt 0 (theta j)).hasStrictFDerivAt.comp theta
    (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).hasStrictFDerivAt

theorem abelDifferential_apply (theta v : Fin N → ℝ) (i : Fin N) :
    D.abelDifferential theta v i = ∑ j : Fin N, D.momentDensity i j (theta j)*v j := by
  simp only [abelDifferential, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

def abelJacobianEquiv (theta : Fin N → ℝ) : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  ((D.abelJacobian theta).toLinearEquiv'
    (Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (D.abelJacobian_det_pos theta).ne'))).toContinuousLinearEquiv

theorem abelJacobianEquiv_eq_differential (theta : Fin N → ℝ) :
    (D.abelJacobianEquiv theta : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) = D.abelDifferential theta := by
  ext v i
  rw [abelDifferential_apply]
  change ((D.abelJacobian theta).mulVec v) i = _
  rfl

theorem isLocalHomeomorph_abelMap : IsLocalHomeomorph D.abelMap := by
  intro theta
  have h : HasStrictFDerivAt D.abelMap
      (D.abelJacobianEquiv theta : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) theta := by
    rw [D.abelJacobianEquiv_eq_differential]
    exact D.hasStrictFDerivAt_abelMap theta
  exact ⟨h.toOpenPartialHomeomorph D.abelMap, h.mem_toOpenPartialHomeomorph_source,
    h.toOpenPartialHomeomorph_coe.symm⟩

#print axioms continuous_momentDensity
#print axioms abelJacobian_det_pos
#print axioms hasStrictFDerivAt_abelMap
#print axioms abelDifferential_apply
#print axioms abelJacobianEquiv_eq_differential
#print axioms isLocalHomeomorph_abelMap

end Cantor.InverseSpectral.Realization.FiniteGapData
