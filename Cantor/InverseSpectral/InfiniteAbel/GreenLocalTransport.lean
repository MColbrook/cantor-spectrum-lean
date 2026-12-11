module

public import Cantor.InverseSpectral.InfiniteAbel.GreenCircleTransport

/-! # Actual transport agrees with every genuine local Green logarithm

This is checked scalar ODE uniqueness: multiplying the actual transport
by the exponential of minus the local logarithm has derivative zero.
The fundamental theorem of calculus identifies its two endpoint values.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open scoped Topology

theorem greenCircleTransport_local_log {u : ℂ → ℝ} {r : ℝ} (hr : 0≤r)
    (hu : ∀ z∈sphere (0 : ℂ) r,HarmonicAt u z) {L : ℂ → ℂ} {a b : ℝ}
    (hL : ∀ s∈uIcc a b,DifferentiableAt ℂ L (circleMap 0 r s))
    (hRe : ∀ s∈uIcc a b,(fun w=>(L w).re)=ᶠ[𝓝 (circleMap 0 r s)] (fun w=> -u w)) :
    greenCircleTransport u r b=greenCircleTransport u r a*
      Complex.exp (L (circleMap 0 r b)-L (circleMap 0 r a)) := by
  let F : ℝ → ℂ := fun s=>Complex.exp (-L (circleMap 0 r s))*greenCircleTransport u r s
  have hF : ∀ s∈uIcc a b,HasDerivAt F 0 s := by
    intro s hs
    have hcomp : HasDerivAt (fun t=>L (circleMap 0 r t))
        (deriv L (circleMap 0 r s)*deriv (circleMap 0 r) s) s := by
      convert! ((hL s hs).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
        (hasDerivAt_circleMap 0 r s) using 1
      simp [mul_comm]
    have hProd := hcomp.neg.cexp.mul (hasDerivAt_greenCircleTransport hr hu s)
    have hD := deriv_eq_complexGreenDifferential_of_re_eq (hL s hs) (hRe s hs)
    convert! hProd using 1
    dsimp only [greenCircleCoefficient]
    rw [hD]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (continuous_const.intervalIntegrable a b)
  have hEq : F b=F a := by
    have hzero : (∫ s in a..b,(0 : ℂ))=0 := by simp
    rw [hzero] at hFTC
    exact sub_eq_zero.mp hFTC.symm
  have hEq' := congrArg (fun w : ℂ=>w*Complex.exp (L (circleMap 0 r b))) hEq
  dsimp only [F] at hEq'
  rw [Complex.exp_neg,Complex.exp_neg] at hEq'
  rw [Complex.exp_sub]
  field_simp [Complex.exp_ne_zero] at hEq' ⊢
  exact hEq'

#print axioms greenCircleTransport_local_log

end Cantor.InverseSpectral.InfiniteAbel
