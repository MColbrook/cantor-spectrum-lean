module

public import Cantor.InverseSpectral.Realization.DivisorAcceleration
public import TauCeti.Geometry.Manifold.VectorField.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs
import all Mathlib.Algebra.Polynomial.Module.Basic

/-! # Actual smooth functions as the coefficient ring for the Green identity

The spatial derivation is canonical `TauCeti.lineDerivation ℝ 1`, whose
evaluation is the actual real derivative. The coefficient extension and its
chain rule are Mathlib's genuine derivation API, not assumed formal rules.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Polynomial Module
open scoped ContDiff Manifold

abbrev SmoothLine := C^∞⟮𝓘(ℝ), ℝ; ℝ⟯

def spatialDerivative : Derivation ℝ SmoothLine SmoothLine :=
  TauCeti.lineDerivation ℝ (1 : ℝ)

@[simp] theorem spatialDerivative_apply (f : SmoothLine) (x : ℝ) :
    spatialDerivative f x=deriv f x :=
  TauCeti.lineDerivation_one_apply_eq_deriv f x

def coefficientDerivative : Derivation ℝ SmoothLine[X] SmoothLine[X] :=
  PolynomialModule.equivPolynomialSelf.compDer spatialDerivative.mapCoeffs

@[simp] theorem coeff_coefficientDerivative (p : SmoothLine[X]) (k : ℕ) :
    (coefficientDerivative p).coeff k=spatialDerivative (p.coeff k) := rfl

@[simp] theorem coefficientDerivative_X : coefficientDerivative (X : SmoothLine[X])=0 := by
  apply Polynomial.ext
  intro k
  rw [coeff_coefficientDerivative, Polynomial.coeff_X]
  split_ifs <;> simp

@[simp] theorem coefficientDerivative_C (f : SmoothLine) :
    coefficientDerivative (C f)=C (spatialDerivative f) := by
  apply Polynomial.ext
  intro k
  rw [coeff_coefficientDerivative, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

/-- Exact chain rule in the actual ring of smooth functions. -/
theorem spatialDerivative_eval (f : SmoothLine) (p : SmoothLine[X]) :
    spatialDerivative (p.eval f) = (coefficientDerivative p).eval f+
      (Polynomial.derivative p).eval f*spatialDerivative f := by
  have hEval : (coefficientDerivative p).eval f =
      PolynomialModule.eval f (spatialDerivative.mapCoeffs p) := by
    change (PolynomialModule.equivPolynomialSelf (spatialDerivative.mapCoeffs p)).eval f = _
    have htransport (m : PolynomialModule SmoothLine SmoothLine) :
        (PolynomialModule.equivPolynomialSelf m).eval f=PolynomialModule.eval f m := by
      induction m using PolynomialModule.induction_linear with
      | zero => simp
      | add a b ha hb => simpa only [map_add,Polynomial.eval_add] using congrArg₂ (·+·) ha hb
      | single k a => simp [smul_eq_mul,mul_comm]
    exact htransport _
  rw [hEval]
  simpa only [smul_eq_mul] using spatialDerivative.apply_eval_eq f p

def evalTime (x : ℝ) : SmoothLine →+* ℝ := (ContMDiffMap.evalAlgHom x).toRingHom

@[simp] theorem evalTime_apply (x : ℝ) (f : SmoothLine) : evalTime x f=f x :=
  by simp [evalTime]

def atTime (x : ℝ) (p : SmoothLine[X]) : ℝ[X] := p.map (evalTime x)

@[simp] theorem coeff_atTime (x : ℝ) (p : SmoothLine[X]) (k : ℕ) :
    (atTime x p).coeff k=p.coeff k x := by simp [atTime,evalTime]

theorem atTime_eval (x : ℝ) (p : SmoothLine[X]) (f : SmoothLine) :
    (atTime x p).eval (f x)=p.eval f x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [atTime] using congrArg₂ (·+·) hp hq
  | monomial k a => simp [atTime,evalTime]

#print axioms spatialDerivative_apply
#print axioms coeff_coefficientDerivative
#print axioms coefficientDerivative_X
#print axioms coefficientDerivative_C
#print axioms spatialDerivative_eval
#print axioms evalTime_apply
#print axioms coeff_atTime
#print axioms atTime_eval

end Cantor.InverseSpectral.Realization
