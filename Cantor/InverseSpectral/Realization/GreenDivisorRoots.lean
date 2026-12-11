module

public import Cantor.InverseSpectral.Realization.GreenDivisorData

/-! # The actual Green error has double zeros at every moving divisor

The first zero is the already proved spectral-curve identity. The second is
the already proved acceleration identity, including nondegenerate endpoint
turning points. The resulting statements concern actual real polynomials
at every actual spatial point.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Polynomial
open scoped ContDiff Manifold

variable {N : ℕ} (D : FiniteGapData N)

theorem greenPolynomial_eval_divisor (q : SmoothLine) (j : Fin N) :
    (greenPolynomial D.divisorPolynomial D.curvePolynomial q).eval (D.smoothDivisor j)=0 := by
  rw [greenPolynomial_eval_root (D.divisorPolynomial_factor j)]
  apply ContMDiffMap.ext
  intro x
  rw [← evalTime_apply x _,← evalTime_apply x (0 : SmoothLine),map_zero]
  simp only [map_sub,map_neg,map_mul,map_pow,map_ofNat]
  simp only [evalTime_apply,D.spatialDerivative_smoothDivisor_apply,
    D.divisorPolynomialRemoved_eval_apply,D.curvePolynomial_eval_apply]
  rw [D.divisorVelocity_curve_identity]
  simp only [divisor]
  ring

theorem derivative_greenPolynomial_eval_divisor (q : SmoothLine) (j : Fin N) :
    (Polynomial.derivative (greenPolynomial D.divisorPolynomial D.curvePolynomial q)).eval
      (D.smoothDivisor j)=0 := by
  rw [greenPolynomial_derivative_eval_root (D.divisorPolynomial_factor j)]
  apply ContMDiffMap.ext
  intro x
  rw [← evalTime_apply x _,← evalTime_apply x (0 : SmoothLine),map_zero]
  simp only [map_neg,map_mul,map_add,map_pow,map_ofNat]
  simp only [evalTime_apply,D.second_spatialDerivative_smoothDivisor_apply,
    D.spatialDerivative_smoothDivisor_apply,D.divisorPolynomialRemoved_eval_apply,
    D.spatialDerivative_removed_eval_apply,D.derivative_curvePolynomial_eval_apply]
  rw [D.divisor_acceleration_identity]
  ring

theorem atTime_greenPolynomial_eval_divisor (q : SmoothLine) (x : ℝ) (j : Fin N) :
    (atTime x (greenPolynomial D.divisorPolynomial D.curvePolynomial q)).eval (D.divisor x j)=0 := by
  change (atTime x (greenPolynomial D.divisorPolynomial D.curvePolynomial q)).eval (D.smoothDivisor j x)=0
  rw [atTime_eval,D.greenPolynomial_eval_divisor]
  rfl

theorem atTime_derivative_greenPolynomial_eval_divisor (q : SmoothLine) (x : ℝ) (j : Fin N) :
    (Polynomial.derivative (atTime x (greenPolynomial D.divisorPolynomial D.curvePolynomial q))).eval
      (D.divisor x j)=0 := by
  rw [atTime,Polynomial.derivative_map]
  change (atTime x (Polynomial.derivative
    (greenPolynomial D.divisorPolynomial D.curvePolynomial q))).eval (D.smoothDivisor j x)=0
  rw [atTime_eval,D.derivative_greenPolynomial_eval_divisor]
  rfl

#print axioms greenPolynomial_eval_divisor
#print axioms derivative_greenPolynomial_eval_divisor
#print axioms atTime_greenPolynomial_eval_divisor
#print axioms atTime_derivative_greenPolynomial_eval_divisor

end Cantor.InverseSpectral.Realization.FiniteGapData
