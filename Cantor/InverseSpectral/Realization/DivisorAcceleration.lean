module

public import Cantor.InverseSpectral.Realization.TurningPoints

/-! # The finite-gap acceleration identity, including turning points

Differentiating the spectral-curve identity gives a velocity factor. The
proved nondegenerate turning-point argument removes it without excluding
gap endpoints or assuming divisor velocities are nonzero.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Filter
open scoped Real ContDiff BigOperators

theorem acceleration_of_spectral_curve
    {u v d P : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hd : ContDiff ℝ ∞ d) (hP : ContDiff ℝ ∞ P)
    (hud : ∀ x, HasDerivAt u (v x) x)
    (hcurve : ∀ x, (v x*d x)^2 = -4*P (u x))
    (hturn : ∀ x, v x=0 → deriv v x≠0) (x : ℝ) :
    deriv v x*(d x)^2+v x*d x*deriv d x+2*deriv P (u x)=0 := by
  have hv' : ContDiff ℝ ∞ (deriv v) := hv.deriv'
  have hd' : ContDiff ℝ ∞ (deriv d) := hd.deriv'
  have hP' : ContDiff ℝ ∞ (deriv P) := hP.deriv'
  let K (y : ℝ) := deriv v y*(d y)^2+v y*d y*deriv d y+2*deriv P (u y)
  have hK : ContDiff ℝ ∞ K :=
    ((hv'.mul (hd.pow 2)).add ((hv.mul hd).mul hd')).add
      (contDiff_const.mul (hP'.comp hu))
  have hprod (y : ℝ) : K y*v y=0 := by
    have hL : HasDerivAt (fun t => (v t*d t)^2)
        (2*(v y*d y)*(deriv v y*d y+v y*deriv d y)) y := by
      convert! (((hv.differentiable (by norm_num) y).hasDerivAt.mul
        (hd.differentiable (by norm_num) y).hasDerivAt).pow 2) using 1 <;> simp
    have hR : HasDerivAt (fun t => -4*P (u t)) (-4*(deriv P (u y)*v y)) y := by
      convert! (((hP.differentiable (by norm_num) (u y)).hasDerivAt.comp y (hud y)).const_mul (-4)) using 1
    have heq : (fun t => (v t*d t)^2)=(fun t => -4*P (u t)) := funext hcurve
    have hder : 2*(v y*d y)*(deriv v y*d y+v y*deriv d y) = -4*(deriv P (u y)*v y) := by
      calc
        _ = deriv (fun t => (v t*d t)^2) y := hL.deriv.symm
        _ = deriv (fun t => -4*P (u t)) y := congrArg (fun f : ℝ → ℝ => deriv f y) heq
        _ = _ := hR.deriv
    dsimp [K]
    nlinarith [hder]
  exact eq_zero_of_product_zero_and_nondegenerate (hK.differentiable (by norm_num))
    (hv.differentiable (by norm_num)) hprod hturn x

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem contDiff_curveValue : ContDiff ℝ ∞ D.curveValue := by
  unfold curveValue
  fun_prop

theorem divisor_acceleration_identity (x : ℝ) (j : Fin N) :
    deriv (fun y => D.divisorVelocity (D.angleOrbit y) j) x*
        (D.divisorDifference (D.angleOrbit x) j)^2+
      D.divisorVelocity (D.angleOrbit x) j*D.divisorDifference (D.angleOrbit x) j*
        deriv (fun y => D.divisorDifference (D.angleOrbit y) j) x+
      2*deriv D.curveValue (D.divisor x j)=0 := by
  have hu : ContDiff ℝ ∞ (fun y => D.divisor y j) :=
    (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).contDiff.comp D.contDiff_divisor
  have hv : ContDiff ℝ ∞ (fun y => D.divisorVelocity (D.angleOrbit y) j) := by
    have heq : (fun y => D.divisorVelocity (D.angleOrbit y) j)=deriv (fun y => D.divisor y j) :=
      funext (fun y => (D.hasDerivAt_divisor y j).deriv.symm)
    rw [heq]
    exact hu.deriv'
  exact acceleration_of_spectral_curve hu hv
    ((D.contDiff_divisorDifference j).comp D.contDiff_angleOrbit) D.contDiff_curveValue
    (fun y => D.hasDerivAt_divisor y j)
    (fun y => D.divisorVelocity_curve_identity (D.angleOrbit y) j)
    (fun y hy => D.divisorVelocity_turning_nondegenerate y j hy) x

#print axioms contDiff_curveValue
#print axioms divisor_acceleration_identity

end FiniteGapData

#print axioms acceleration_of_spectral_curve

end Cantor.InverseSpectral.Realization
