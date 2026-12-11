module

public import Cantor.InverseSpectral.Realization.GreenTrace
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Actual complex-energy evaluation of smooth real polynomial coefficients

The evaluation homomorphism converts the genuine coefficient derivation into
the actual spatial derivative of a complex-valued function. No formal
derivative rule is imposed on the resulting Green numerator.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Polynomial
open scoped BigOperators ContDiff Manifold

def energyEval (z : ℂ) (x : ℝ) : SmoothLine[X] →+* ℂ :=
  Polynomial.eval₂RingHom (Complex.ofRealHom.comp (evalTime x)) z

@[simp] theorem energyEval_C (z : ℂ) (x : ℝ) (a : SmoothLine) :
    energyEval z x (C a)=(a x : ℂ) := by simp [energyEval]

@[simp] theorem energyEval_X (z : ℂ) (x : ℝ) : energyEval z x X=z := by simp [energyEval]

@[simp] theorem energyEval_monomial (z : ℂ) (x : ℝ) (n : ℕ) (a : SmoothLine) :
    energyEval z x (monomial n a)=(a x : ℂ)*z^n := by simp [energyEval]

theorem coefficientDerivative_monomial (n : ℕ) (a : SmoothLine) :
    coefficientDerivative (monomial n a)=monomial n (spatialDerivative a) := by
  apply Polynomial.ext
  intro k
  rw [coeff_coefficientDerivative,coeff_monomial,coeff_monomial]
  simp only [Finsupp.single_apply]
  split_ifs <;> simp

theorem hasDerivAt_energyEval (z : ℂ) (p : SmoothLine[X]) (x : ℝ) :
    HasDerivAt (fun y : ℝ => energyEval z y p)
      (energyEval z x (coefficientDerivative p)) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert! hp.add hq using 1 <;> simp only [map_add]
    funext y
    rfl
  | monomial n a =>
    have ha : HasDerivAt (a : ℝ → ℝ) (spatialDerivative a x) x := by
      rw [spatialDerivative_apply]
      exact (a.contMDiff.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    simpa only [energyEval_monomial,coefficientDerivative_monomial] using
      ha.ofReal_comp.mul_const (z^n)

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

def greenNumerator (z : ℂ) (x : ℝ) : ℂ := energyEval z x D.divisorPolynomial

def greenNumeratorDerivative (z : ℂ) (x : ℝ) : ℂ :=
  energyEval z x (coefficientDerivative D.divisorPolynomial)

def greenNumeratorSecondDerivative (z : ℂ) (x : ℝ) : ℂ :=
  energyEval z x (coefficientDerivative (coefficientDerivative D.divisorPolynomial))

theorem greenNumerator_eq_prod (z : ℂ) (x : ℝ) :
    D.greenNumerator z x=∏j : Fin N, (z-(D.divisor x j : ℂ)) := by
  simp [greenNumerator,divisorPolynomial,map_prod]

theorem hasDerivAt_greenNumerator (z : ℂ) (x : ℝ) :
    HasDerivAt (D.greenNumerator z) (D.greenNumeratorDerivative z x) x :=
  hasDerivAt_energyEval z _ x

theorem hasDerivAt_greenNumeratorDerivative (z : ℂ) (x : ℝ) :
    HasDerivAt (D.greenNumeratorDerivative z) (D.greenNumeratorSecondDerivative z x) x :=
  hasDerivAt_energyEval z _ x

theorem energyEval_curvePolynomial (z : ℂ) (x : ℝ) :
    energyEval z x D.curvePolynomial =
      z*∏j : Fin N, ((z-(D.left j : ℂ))*(z-(D.right j : ℂ))) := by
  simp [curvePolynomial,realCurvePolynomial,Polynomial.map_prod]

theorem complex_green_identity (z : ℂ) (x : ℝ) :
    2*D.greenNumerator z x*D.greenNumeratorSecondDerivative z x-
      (D.greenNumeratorDerivative z x)^2-
      4*((D.finiteTracePotential (physicalDirection N) x : ℝ)-z)*(D.greenNumerator z x)^2 =
      4*(z*∏j : Fin N, ((z-(D.left j : ℂ))*(z-(D.right j : ℂ)))) := by
  have h := congrArg (energyEval z x) D.green_identity
  simpa only [map_sub,map_mul,map_pow,map_ofNat,energyEval_C,energyEval_X,
    D.smoothTrace_apply,D.energyEval_curvePolynomial,greenNumerator,
    greenNumeratorDerivative,greenNumeratorSecondDerivative] using h

#print axioms greenNumerator_eq_prod
#print axioms hasDerivAt_greenNumerator
#print axioms hasDerivAt_greenNumeratorDerivative
#print axioms energyEval_curvePolynomial
#print axioms complex_green_identity

end FiniteGapData

#print axioms energyEval_C
#print axioms energyEval_X
#print axioms energyEval_monomial
#print axioms coefficientDerivative_monomial
#print axioms hasDerivAt_energyEval

end Cantor.InverseSpectral.Realization
