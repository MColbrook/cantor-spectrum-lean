module

public import Cantor.InverseSpectral.Realization.SmoothPolynomial

/-! # Exact Green-polynomial algebra over actual smooth functions

The identity is cleared of denominators: `2 F Fxx-Fx²-4(q-z)F²=4P`.
At a divisor root, its value is the spectral-curve identity and its formal
z-derivative is precisely the acceleration identity. All spatial derivatives
are the already identified genuine smooth-function derivation.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Polynomial
open scoped ContDiff Manifold

theorem coefficientDerivative_mul (p q : SmoothLine[X]) :
    coefficientDerivative (p*q)=p*coefficientDerivative q+q*coefficientDerivative p := by
  simpa only [smul_eq_mul] using coefficientDerivative.leibniz p q

theorem coefficientDerivative_factor {F B : SmoothLine[X]} {a : SmoothLine}
    (hF : F=(X-C a)*B) :
    coefficientDerivative F = -C (spatialDerivative a)*B+(X-C a)*coefficientDerivative B := by
  rw [hF,coefficientDerivative_mul]
  simp only [map_sub,coefficientDerivative_X,coefficientDerivative_C,zero_sub]
  ring

theorem secondCoefficientDerivative_factor {F B : SmoothLine[X]} {a : SmoothLine}
    (hF : F=(X-C a)*B) :
    coefficientDerivative (coefficientDerivative F) =
      -C (spatialDerivative (spatialDerivative a))*B-
      2*C (spatialDerivative a)*coefficientDerivative B+
      (X-C a)*coefficientDerivative (coefficientDerivative B) := by
  rw [coefficientDerivative_factor hF]
  simp only [map_add,map_neg,map_sub,coefficientDerivative_mul,
    coefficientDerivative_C,coefficientDerivative_X,zero_sub]
  ring

theorem root_coefficientDerivative_eval {F B : SmoothLine[X]} {a : SmoothLine}
    (hF : F=(X-C a)*B) :
    (coefficientDerivative F).eval a = -spatialDerivative a*B.eval a := by
  rw [coefficientDerivative_factor hF]
  simp

theorem root_secondCoefficientDerivative_eval {F B : SmoothLine[X]} {a : SmoothLine}
    (hF : F=(X-C a)*B) :
    (coefficientDerivative (coefficientDerivative F)).eval a =
      -spatialDerivative (spatialDerivative a)*B.eval a-
        2*spatialDerivative a*(coefficientDerivative B).eval a := by
  rw [secondCoefficientDerivative_factor hF]
  simp

theorem root_derivativeCoefficientDerivative_eval {F B : SmoothLine[X]} {a : SmoothLine}
    (hF : F=(X-C a)*B) :
    (Polynomial.derivative (coefficientDerivative F)).eval a =
      -spatialDerivative a*(Polynomial.derivative B).eval a+(coefficientDerivative B).eval a := by
  rw [coefficientDerivative_factor hF]
  simp [Polynomial.derivative_mul]

def greenPolynomial (F P : SmoothLine[X]) (q : SmoothLine) : SmoothLine[X] :=
  2*F*coefficientDerivative (coefficientDerivative F)-(coefficientDerivative F)^2-
    4*(C q-X)*F^2-4*P

theorem greenPolynomial_eval_root {F B P : SmoothLine[X]} {a q : SmoothLine}
    (hF : F=(X-C a)*B) :
    (greenPolynomial F P q).eval a =
      -(spatialDerivative a*B.eval a)^2-4*P.eval a := by
  have hroot : F.eval a=0 := by rw [hF]; simp
  rw [greenPolynomial]
  simp [hroot,root_coefficientDerivative_eval hF]

theorem greenPolynomial_derivative_eval_root {F B P : SmoothLine[X]} {a q : SmoothLine}
    (hF : F=(X-C a)*B) :
    (Polynomial.derivative (greenPolynomial F P q)).eval a =
      -2*(spatialDerivative (spatialDerivative a)*(B.eval a)^2+
        spatialDerivative a*B.eval a*spatialDerivative (B.eval a)+
        2*(Polynomial.derivative P).eval a) := by
  have hroot : F.eval a=0 := by rw [hF]; simp
  have hz : (Polynomial.derivative F).eval a=B.eval a := by
    rw [hF]
    simp [Polynomial.derivative_mul]
  simp [greenPolynomial,Polynomial.derivative_mul,Polynomial.derivative_pow,hroot,hz,
    root_coefficientDerivative_eval hF,root_secondCoefficientDerivative_eval hF,
    root_derivativeCoefficientDerivative_eval hF,spatialDerivative_eval]
  ring

#print axioms coefficientDerivative_mul
#print axioms coefficientDerivative_factor
#print axioms secondCoefficientDerivative_factor
#print axioms root_coefficientDerivative_eval
#print axioms root_secondCoefficientDerivative_eval
#print axioms root_derivativeCoefficientDerivative_eval
#print axioms greenPolynomial_eval_root
#print axioms greenPolynomial_derivative_eval_root

end Cantor.InverseSpectral.Realization
