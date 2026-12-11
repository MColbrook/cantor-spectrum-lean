module

public import Cantor.InverseSpectral.Realization.SmoothDivisor

/-! # Removing the apparent divisor-velocity cancellation at gap endpoints

The angular velocity is nonzero everywhere. Consequently a zero of a gap
divisor's velocity is a nondegenerate turning point. Differentiating a
vanishing product therefore removes that velocity factor even at endpoints.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Filter
open scoped Real ContDiff

theorem sine_velocity_turning_nondegenerate
    {theta v : ℝ → ℝ} {w x : ℝ} (hw : w≠0)
    (htheta : HasDerivAt theta (v x) x) (hv : DifferentiableAt ℝ v x) (hv0 : v x≠0)
    (hzero : (w*Real.sin (theta x)/2)*v x=0) :
    deriv (fun y => (w*Real.sin (theta y)/2)*v y) x≠0 := by
  have hs : Real.sin (theta x)=0 := by
    have hprod : w*Real.sin (theta x)/2=0 := (mul_eq_zero.mp hzero).resolve_right hv0
    have hprod' : w*Real.sin (theta x)=0 := by linarith
    exact (mul_eq_zero.mp hprod').resolve_left hw
  have hc : Real.cos (theta x)≠0 := by
    intro hc
    have h := Real.sin_sq_add_cos_sq (theta x)
    rw [hs,hc] at h
    norm_num at h
  have hd : HasDerivAt (fun y => (w*Real.sin (theta y)/2)*v y)
      ((w*(Real.cos (theta x)*v x)/2)*v x+(w*Real.sin (theta x)/2)*deriv v x) x := by
    convert! (((htheta.sin).const_mul w).div_const 2).mul hv.hasDerivAt using 1
  rw [hd.deriv,hs]
  simp only [mul_zero,zero_div,zero_mul,add_zero]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hw (mul_ne_zero hc hv0)) (by norm_num)) hv0

theorem eq_zero_of_product_zero_and_nondegenerate
    {f v : ℝ → ℝ} (hf : Differentiable ℝ f) (hv : Differentiable ℝ v)
    (hprod : ∀ x, f x*v x=0)
    (hturn : ∀ x, v x=0 → deriv v x≠0) (x : ℝ) : f x=0 := by
  by_cases hx : v x=0
  · have hd := (hf x).hasDerivAt.mul (hv x).hasDerivAt
    have heq : f*v=(fun _ => (0 : ℝ)) := funext hprod
    have hder : deriv f x*v x+f x*deriv v x=0 := by
      rw [← hd.deriv,heq]
      simp
    have hp : f x*deriv v x=0 := by simpa only [hx,mul_zero,zero_add] using hder
    exact (mul_eq_zero.mp hp).resolve_right (hturn x hx)
  · exact (mul_eq_zero.mp (hprod x)).resolve_right hx

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem angleVelocity_ne_zero (theta : Fin N → ℝ) (j : Fin N) : D.angleVelocity theta j≠0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (D.branchWeight_pos j (theta j)).ne'
    (D.divisorDifference_ne_zero theta j))

theorem differentiable_divisorVelocity (j : Fin N) :
    Differentiable ℝ (fun x => D.divisorVelocity (D.angleOrbit x) j) := by
  have htheta : ContDiff ℝ ∞ (fun x => D.angleOrbit x j) :=
    (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).contDiff.comp D.contDiff_angleOrbit
  have hv : ContDiff ℝ ∞ (fun x => D.angleVelocity (D.angleOrbit x) j) :=
    (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).contDiff.comp
      (D.contDiff_angleVelocity.comp D.contDiff_angleOrbit)
  have hvel : ContDiff ℝ ∞ (fun x =>
      ((D.right j-D.left j)*Real.sin (D.angleOrbit x j)/2)*D.angleVelocity (D.angleOrbit x) j) :=
    ((contDiff_const.mul htheta.sin).div_const 2).mul hv
  exact hvel.differentiable (by norm_num)

theorem divisorVelocity_turning_nondegenerate (x : ℝ) (j : Fin N)
    (hzero : D.divisorVelocity (D.angleOrbit x) j=0) :
    deriv (fun y => D.divisorVelocity (D.angleOrbit y) j) x≠0 := by
  have htheta : HasDerivAt (fun y => D.angleOrbit y j)
      (D.angleVelocity (D.angleOrbit x) j) x :=
    (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
      (D.hasDerivAt_angleOrbit x)
  have hv : Differentiable ℝ (fun y => D.angleVelocity (D.angleOrbit y) j) :=
    ((ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).contDiff.comp
      (D.contDiff_angleVelocity.comp D.contDiff_angleOrbit)).differentiable (by norm_num)
  exact sine_velocity_turning_nondegenerate (sub_pos.mpr (D.width_pos j)).ne'
    htheta (hv x) (D.angleVelocity_ne_zero _ _) hzero

#print axioms angleVelocity_ne_zero
#print axioms differentiable_divisorVelocity
#print axioms divisorVelocity_turning_nondegenerate

end FiniteGapData

#print axioms sine_velocity_turning_nondegenerate
#print axioms eq_zero_of_product_zero_and_nondegenerate

end Cantor.InverseSpectral.Realization
