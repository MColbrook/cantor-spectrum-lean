module

public import Cantor.InverseSpectral.Realization.FiniteAbelMap
public import Mathlib.Algebra.Polynomial.Monic

/-! # Constructed finite-gap critical polynomial

The monic numerator of the finite quasimomentum differential is determined
by its actual zero gap periods. Its coefficients are constructed by the
invertible, already proved positive, weighted moment matrix. No polynomial
or period-existence hypothesis is introduced.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Matrix MeasureTheory Polynomial Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def criticalMomentEquiv : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
  D.periodMatrix.transpose.toLinearEquiv'
    (Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_transpose]
      exact D.periodMatrix_det_pos.ne')))

def criticalTopMoment (j : Fin N) : ℝ :=
  ∫theta in Ioc 0 (2*Real.pi), D.node j theta^N*D.branchWeight j theta

def criticalCoefficients : Fin N → ℝ :=
  D.criticalMomentEquiv.symm D.criticalTopMoment

theorem criticalCoefficients_period (j : Fin N) :
    (∑i : Fin N, D.criticalCoefficients i*D.periodMatrix i j)=D.criticalTopMoment j := by
  have h := congrFun (D.criticalMomentEquiv.apply_symm_apply D.criticalTopMoment) j
  change (D.periodMatrix.transpose.mulVec D.criticalCoefficients) j=_ at h
  simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm] using h

def criticalPolynomial : ℝ[X] :=
  X^N-∑i : Fin N, C (D.criticalCoefficients i)*X^(i : ℕ)

theorem criticalPolynomial_eval (x : ℝ) :
    D.criticalPolynomial.eval x=x^N-∑i : Fin N, D.criticalCoefficients i*x^(i : ℕ) := by
  simp [criticalPolynomial,Polynomial.eval_finsetSum]

theorem criticalPolynomial_monic : D.criticalPolynomial.Monic :=
  Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt D.criticalCoefficients)

theorem criticalPolynomial_degree : D.criticalPolynomial.degree=N := by
  unfold criticalPolynomial
  rw [Polynomial.degree_sub_eq_left_of_degree_lt]
  · simp
  · simpa only [Polynomial.degree_X_pow] using Polynomial.degree_sum_fin_lt D.criticalCoefficients

theorem criticalPolynomial_zero_period (j : Fin N) :
    (∫theta in Ioc 0 (2*Real.pi),
      D.criticalPolynomial.eval (D.node j theta)*D.branchWeight j theta)=0 := by
  have htop : IntegrableOn (fun theta => D.node j theta^N*D.branchWeight j theta)
      (Ioc 0 (2*Real.pi)) :=
    ((D.continuous_node j).pow N |>.mul (D.continuous_branchWeight j)).integrableOn_Ioc
  have hi (i : Fin N) : IntegrableOn (fun theta =>
      D.criticalCoefficients i*(D.node j theta^(i : ℕ)*D.branchWeight j theta))
      (Ioc 0 (2*Real.pi)) :=
    ((D.continuous_node j).pow (i : ℕ) |>.mul
      (D.continuous_branchWeight j)).integrableOn_Ioc.const_mul _
  simp_rw [D.criticalPolynomial_eval,sub_mul,Finset.sum_mul,mul_assoc]
  rw [integral_sub htop (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul]
  change D.criticalTopMoment j-(∑i : Fin N,
    D.criticalCoefficients i*D.periodMatrix i j)=0
  rw [D.criticalCoefficients_period,sub_self]

#print axioms criticalCoefficients_period
#print axioms criticalPolynomial_eval
#print axioms criticalPolynomial_monic
#print axioms criticalPolynomial_degree
#print axioms criticalPolynomial_zero_period

end Cantor.InverseSpectral.Realization.FiniteGapData
