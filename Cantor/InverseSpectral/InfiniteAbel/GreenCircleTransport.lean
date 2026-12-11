module

public import Cantor.InverseSpectral.InfiniteAbel.GreenDifferential
public import Cantor.Operators.RiccatiWeyl

/-! # Constructed nonvanishing transport of the actual Green differential

The transport is the literal exponential integral of the actual
holomorphic Green differential along the circle. Its ordinary ODE,
normalization, nonvanishing and final multiplier are checked. The scalar
exponential-integral derivative reuses `Cantor.Operators.RiccatiWeyl`,
whose proof is the canonical fundamental theorem of calculus.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators
open scoped Topology

def greenCircleCoefficient (u : ℂ → ℝ) (r t : ℝ) : ℂ :=
  complexGreenDifferential u (circleMap 0 r t)*deriv (circleMap 0 r) t

def greenCircleTransport (u : ℂ → ℝ) (r t : ℝ) : ℂ :=
  riccatiWeylSolution (greenCircleCoefficient u r) t

theorem continuous_greenCircleCoefficient {u : ℂ → ℝ} {r : ℝ} (hr : 0≤r)
    (hu : ∀ z∈sphere (0 : ℂ) r,HarmonicAt u z) : Continuous (greenCircleCoefficient u r) := by
  have hA : ContinuousOn (complexGreenDifferential u) (sphere (0 : ℂ) r) :=
    fun z hz => (differentiableAt_complexGreenDifferential (hu z hz)).continuousAt.continuousWithinAt
  have hc : Continuous (fun t => complexGreenDifferential u (circleMap 0 r t)) :=
    hA.comp_continuous (continuous_circleMap 0 r) (fun t=>circleMap_mem_sphere 0 hr t)
  exact hc.mul (by simp only [funext (deriv_circleMap 0 r)]; fun_prop)

theorem greenCircleTransport_zero (u : ℂ → ℝ) (r : ℝ) : greenCircleTransport u r 0=1 :=
  riccatiWeylSolution_zero _

theorem greenCircleTransport_ne_zero (u : ℂ → ℝ) (r t : ℝ) : greenCircleTransport u r t≠0 :=
  riccatiWeylSolution_ne_zero _ _

theorem hasDerivAt_greenCircleTransport {u : ℂ → ℝ} {r : ℝ} (hr : 0≤r)
    (hu : ∀ z∈sphere (0 : ℂ) r,HarmonicAt u z) (t : ℝ) :
    HasDerivAt (greenCircleTransport u r)
      (greenCircleCoefficient u r t*greenCircleTransport u r t) t :=
  hasDerivAt_riccatiWeylSolution (continuous_greenCircleCoefficient hr hu) t

theorem greenCircleTransport_two_pi (u : ℂ → ℝ) (r : ℝ) :
    greenCircleTransport u r (2*Real.pi)=
      Complex.exp (∮ z in C(0,r),complexGreenDifferential u z) := by
  unfold greenCircleTransport riccatiWeylSolution circleIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [greenCircleCoefficient,smul_eq_mul,mul_comm]

theorem re_greenCircleCoefficient {u : ℂ → ℝ} {r : ℝ} (hr : 0≤r)
    (hu : ∀ z∈sphere (0 : ℂ) r,HarmonicAt u z) (t : ℝ) :
    HasDerivAt (fun s=> -u (circleMap 0 r s)) (greenCircleCoefficient u r t).re t := by
  have huDiff := (hu _ (circleMap_mem_sphere 0 hr t)).1.differentiableAt two_ne_zero
  have h := (huDiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 r t)).neg
  convert! h using 1
  convert! re_complexGreenDifferential_mul huDiff (circleMap 0 r t*I) using 1
  simp only [greenCircleCoefficient,deriv_circleMap]

theorem norm_greenCircleTransport {u : ℂ → ℝ} {r : ℝ} (hr : 0≤r)
    (hu : ∀ z∈sphere (0 : ℂ) r,HarmonicAt u z) (t : ℝ) :
    ‖greenCircleTransport u r t‖=Real.exp (-u (circleMap 0 r t)+u (circleMap 0 r 0)) := by
  have hc := continuous_greenCircleCoefficient hr hu
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => re_greenCircleCoefficient hr hu s) (hc.re.intervalIntegrable 0 t)
  have hRe : (∫ s in (0 : ℝ)..t,greenCircleCoefficient u r s).re =
      -u (circleMap 0 r t)+u (circleMap 0 r 0) := by
    have hmap : (∫ s in (0 : ℝ)..t,greenCircleCoefficient u r s).re =
        ∫ s in (0 : ℝ)..t,(greenCircleCoefficient u r s).re := by
      convert! (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)).symm using 1
      infer_instance
    rw [hmap]
    simpa only [sub_neg_eq_add] using hFTC
  change ‖Complex.exp (∫ s in (0 : ℝ)..t,greenCircleCoefficient u r s)‖=_
  rw [Complex.norm_exp,hRe]

#print axioms continuous_greenCircleCoefficient
#print axioms greenCircleTransport_zero
#print axioms greenCircleTransport_ne_zero
#print axioms hasDerivAt_greenCircleTransport
#print axioms greenCircleTransport_two_pi
#print axioms re_greenCircleCoefficient
#print axioms norm_greenCircleTransport

end Cantor.InverseSpectral.InfiniteAbel
