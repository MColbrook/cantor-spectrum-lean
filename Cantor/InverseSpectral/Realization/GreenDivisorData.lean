module

public import Cantor.InverseSpectral.Realization.GreenPolynomialAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Actual smooth divisor and curve polynomial data for the Green identity -/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Polynomial Set
open scoped BigOperators ContDiff Manifold

variable {N : ℕ} (D : FiniteGapData N)

def smoothDivisor (j : Fin N) : SmoothLine :=
  ⟨fun x => D.divisor x j,
    ((ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).contDiff.comp D.contDiff_divisor).contMDiff⟩

@[simp] theorem smoothDivisor_apply (j : Fin N) (x : ℝ) : D.smoothDivisor j x=D.divisor x j := rfl

@[simp] theorem spatialDerivative_smoothDivisor_apply (j : Fin N) (x : ℝ) :
    spatialDerivative (D.smoothDivisor j) x=D.divisorVelocity (D.angleOrbit x) j := by
  rw [spatialDerivative_apply]
  exact (D.hasDerivAt_divisor x j).deriv

theorem second_spatialDerivative_smoothDivisor_apply (j : Fin N) (x : ℝ) :
    spatialDerivative (spatialDerivative (D.smoothDivisor j)) x =
      deriv (fun y => D.divisorVelocity (D.angleOrbit y) j) x := by
  rw [spatialDerivative_apply]
  congr 1
  exact funext (fun y => D.spatialDerivative_smoothDivisor_apply j y)

def divisorPolynomial : SmoothLine[X] := ∏ j : Fin N, (X-C (D.smoothDivisor j))

def divisorPolynomialRemoved (j : Fin N) : SmoothLine[X] :=
  ∏ k∈Finset.univ.erase j, (X-C (D.smoothDivisor k))

theorem divisorPolynomial_factor (j : Fin N) :
    D.divisorPolynomial=(X-C (D.smoothDivisor j))*D.divisorPolynomialRemoved j := by
  exact (Finset.mul_prod_erase Finset.univ (fun k : Fin N => X-C (D.smoothDivisor k)) (Finset.mem_univ j)).symm

@[simp] theorem divisorPolynomialRemoved_eval_apply (j : Fin N) (x : ℝ) :
    (D.divisorPolynomialRemoved j).eval (D.smoothDivisor j) x=
      D.divisorDifference (D.angleOrbit x) j := by
  rw [← atTime_eval]
  simp [atTime,divisorPolynomialRemoved,divisorDifference,divisor,
    Polynomial.map_prod,Polynomial.eval_prod]

theorem spatialDerivative_removed_eval_apply (j : Fin N) (x : ℝ) :
    spatialDerivative ((D.divisorPolynomialRemoved j).eval (D.smoothDivisor j)) x =
      deriv (fun y => D.divisorDifference (D.angleOrbit y) j) x := by
  rw [spatialDerivative_apply]
  congr 1
  exact funext (fun y => D.divisorPolynomialRemoved_eval_apply j y)

def realCurvePolynomial : ℝ[X] :=
  X*∏ j : Fin N, ((X-C (D.left j))*(X-C (D.right j)))

def curvePolynomial : SmoothLine[X] := D.realCurvePolynomial.map (algebraMap ℝ SmoothLine)

theorem realCurvePolynomial_eval : (fun z : ℝ => D.realCurvePolynomial.eval z)=D.curveValue := by
  funext z
  simp [realCurvePolynomial,curveValue,Polynomial.eval_prod]

theorem atTime_curvePolynomial (x : ℝ) : atTime x D.curvePolynomial=D.realCurvePolynomial := by
  unfold atTime curvePolynomial
  rw [Polynomial.map_map]
  have heq : (evalTime x).comp (algebraMap ℝ SmoothLine)=RingHom.id ℝ := by
    ext t
    simp [evalTime]
  rw [heq,Polynomial.map_id]

@[simp] theorem curvePolynomial_eval_apply (j : Fin N) (x : ℝ) :
    D.curvePolynomial.eval (D.smoothDivisor j) x=D.curveValue (D.divisor x j) := by
  rw [← atTime_eval, D.atTime_curvePolynomial]
  exact congrFun D.realCurvePolynomial_eval _

@[simp] theorem derivative_curvePolynomial_eval_apply (j : Fin N) (x : ℝ) :
    (Polynomial.derivative D.curvePolynomial).eval (D.smoothDivisor j) x =
      deriv D.curveValue (D.divisor x j) := by
  rw [← atTime_eval]
  have hmap : atTime x (Polynomial.derivative D.curvePolynomial)=
      Polynomial.derivative D.realCurvePolynomial := by
    rw [atTime,← Polynomial.derivative_map,← D.atTime_curvePolynomial x]
    rfl
  rw [hmap]
  have h := (D.realCurvePolynomial.hasDerivAt (D.divisor x j)).deriv
  rw [D.realCurvePolynomial_eval] at h
  exact h.symm

#print axioms smoothDivisor_apply
#print axioms spatialDerivative_smoothDivisor_apply
#print axioms second_spatialDerivative_smoothDivisor_apply
#print axioms divisorPolynomial_factor
#print axioms divisorPolynomialRemoved_eval_apply
#print axioms spatialDerivative_removed_eval_apply
#print axioms realCurvePolynomial_eval
#print axioms atTime_curvePolynomial
#print axioms curvePolynomial_eval_apply
#print axioms derivative_curvePolynomial_eval_apply

end Cantor.InverseSpectral.Realization.FiniteGapData
