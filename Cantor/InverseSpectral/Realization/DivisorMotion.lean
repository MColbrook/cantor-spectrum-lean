module

public import Cantor.InverseSpectral.Realization.DubrovinDirection

/-! # Actual finite-gap divisor motion and the spectral-curve identity -/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Real

variable {N : ℕ} (D : FiniteGapData N)

theorem hasDerivAt_node (j : Fin N) (theta : ℝ) :
    HasDerivAt (D.node j) ((D.right j-D.left j)*Real.sin theta/2) theta := by
  have h := (hasDerivAt_const theta (D.left j)).add
    (((hasDerivAt_const theta (D.right j-D.left j)).mul
      ((hasDerivAt_const theta (1 : ℝ)).sub (Real.hasDerivAt_cos theta))).div_const 2)
  convert! h using 1 <;> simp [node]

def divisor (x : ℝ) : Fin N → ℝ := fun j => D.node j (D.angleOrbit x j)

def divisorVelocity (theta : Fin N → ℝ) : Fin N → ℝ := fun j =>
  ((D.right j-D.left j)*Real.sin (theta j)/2)*D.angleVelocity theta j

theorem hasDerivAt_divisor (x : ℝ) (j : Fin N) :
    HasDerivAt (fun y => D.divisor y j) (D.divisorVelocity (D.angleOrbit x) j) x := by
  have hj : HasDerivAt (fun y => D.angleOrbit y j) (D.angleVelocity (D.angleOrbit x) j) x := by
    exact (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
      (D.hasDerivAt_angleOrbit x)
  exact (D.hasDerivAt_node j (D.angleOrbit x j)).comp x hj

def curveValue (z : ℝ) : ℝ :=
  z*∏ k : Fin N, ((z-D.left k)*(z-D.right k))

theorem curveValue_node (j : Fin N) (theta : ℝ) :
    D.curveValue (D.node j theta) =
      -(D.node j theta-D.left j)*(D.right j-D.node j theta)*D.branchDenominator j theta := by
  unfold curveValue branchDenominator
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k : Fin N => (D.node j theta-D.left k)*(D.node j theta-D.right k)) (Finset.mem_univ j)]
  ring

theorem endpoint_product_sin (j : Fin N) (theta : ℝ) :
    (D.node j theta-D.left j)*(D.right j-D.node j theta) =
      (D.right j-D.left j)^2*(Real.sin theta)^2/4 := by
  have h := congrArg (fun r : ℝ => (D.right j-D.left j)^2*r)
    (Real.sin_sq_add_cos_sq theta)
  dsimp [node]
  nlinarith [h]

theorem divisorVelocity_mul_difference (theta : Fin N → ℝ) (j : Fin N) :
    D.divisorVelocity theta j*D.divisorDifference theta j =
      -(D.right j-D.left j)*Real.sin (theta j)*Real.sqrt (D.branchDenominator j (theta j)) := by
  dsimp [divisorVelocity,angleVelocity,branchWeight]
  field_simp [D.divisorDifference_ne_zero theta j,
    (Real.sqrt_pos.mpr (D.branchDenominator_pos j (theta j))).ne']

/-- The actual divisor motion satisfies the exact finite-gap spectral curve
equation, with the denominator cleared and all endpoints included. -/
theorem divisorVelocity_curve_identity (theta : Fin N → ℝ) (j : Fin N) :
    (D.divisorVelocity theta j*D.divisorDifference theta j)^2 =
      -4*D.curveValue (D.node j (theta j)) := by
  rw [D.divisorVelocity_mul_difference, mul_pow, mul_pow,
    Real.sq_sqrt (D.branchDenominator_pos j (theta j)).le, D.curveValue_node,
    show -(D.node j (theta j)-D.left j)*(D.right j-D.node j (theta j))*
      D.branchDenominator j (theta j) =
      -((D.node j (theta j)-D.left j)*(D.right j-D.node j (theta j)))*
        D.branchDenominator j (theta j) by ring,
    D.endpoint_product_sin]
  ring

#print axioms hasDerivAt_node
#print axioms hasDerivAt_divisor
#print axioms curveValue_node
#print axioms endpoint_product_sin
#print axioms divisorVelocity_mul_difference
#print axioms divisorVelocity_curve_identity

end Cantor.InverseSpectral.Realization.FiniteGapData
