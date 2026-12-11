module

public import Cantor.InverseSpectral.Realization.ComplexEnergy

/-! # Actual finite-gap Riccati coefficients

The cleared Green identity proves the genuine Riccati ODE for either choice
of its constant discriminant square root. The positive initial branch and
the square-integrable Weyl interpretation are subsequent constructions.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Polynomial
open scoped BigOperators

theorem riccati_algebra {f df ddf q z P c : ℂ} (hf : f≠0)
    (hgreen : 2*f*ddf-df^2-4*(q-z)*f^2=4*P) (hc : c^2 = -4*P) :
    (ddf*(2*f)-(df+c)*(2*df))/(2*f)^2 = q-z-((df+c)/(2*f))^2 := by
  field_simp
  linear_combination hgreen+hc

theorem complex_sub_ofReal_ne_zero {z : ℂ} (hz : z.im≠0) (a : ℝ) : z-(a : ℂ)≠0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  exact hz hi

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

def complexCurve (z : ℂ) : ℂ :=
  (D.realCurvePolynomial.map Complex.ofRealHom).eval z

theorem complexCurve_eq_prod (z : ℂ) :
    D.complexCurve z=z*∏j : Fin N, ((z-(D.left j : ℂ))*(z-(D.right j : ℂ))) := by
  simp [complexCurve,realCurvePolynomial,Polynomial.map_prod,Polynomial.eval_prod]

theorem greenNumerator_ne_zero {z : ℂ} (hz : z.im≠0) (x : ℝ) : D.greenNumerator z x≠0 := by
  rw [D.greenNumerator_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => complex_sub_ofReal_ne_zero hz _)

def weylCoefficient (z c : ℂ) (x : ℝ) : ℂ :=
  (D.greenNumeratorDerivative z x+c)/(2*D.greenNumerator z x)

theorem hasDerivAt_weylCoefficient {z c : ℂ} (hz : z.im≠0)
    (hc : c^2 = -4*D.complexCurve z) (x : ℝ) :
    HasDerivAt (D.weylCoefficient z c)
      ((D.finiteTracePotential (physicalDirection N) x : ℂ)-z-(D.weylCoefficient z c x)^2) x := by
  have hF := D.greenNumerator_ne_zero hz x
  have hd := ((D.hasDerivAt_greenNumeratorDerivative z x).add_const c).div
    ((D.hasDerivAt_greenNumerator z x).const_mul 2) (mul_ne_zero (by norm_num) hF)
  have hg := D.complex_green_identity z x
  rw [← D.complexCurve_eq_prod] at hg
  have halg := riccati_algebra hF hg hc
  rw [halg] at hd
  convert! hd using 1

theorem continuous_weylCoefficient {z c : ℂ} (hz : z.im≠0)
    (hc : c^2 = -4*D.complexCurve z) : Continuous (D.weylCoefficient z c) :=
  continuous_iff_continuousAt.mpr (fun x => (D.hasDerivAt_weylCoefficient hz hc x).continuousAt)

#print axioms complexCurve_eq_prod
#print axioms greenNumerator_ne_zero
#print axioms hasDerivAt_weylCoefficient
#print axioms continuous_weylCoefficient

end FiniteGapData

#print axioms riccati_algebra
#print axioms complex_sub_ofReal_ne_zero

end Cantor.InverseSpectral.Realization
