module

public import Cantor.InverseSpectral.InfiniteAbel.AdditiveSlitBranchLimits

/-! # Exact additive circle jump of actual slit logarithms

The genuine derivative of the slit logarithm is the actual Green
differential. Mathlib's fundamental theorem with full endpoint limits
therefore retains the entire additive period, including its integer
part. Taking a half-exponential occurs only after this exact identity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.Operators
open scoped Topology ENNReal

theorem additive_slit_jump_eq_circleIntegral {u : ℂ→ℝ} {r : ℝ} (hr : 0<r)
    (hu : ∀z∈sphere (0 : ℂ) r,HarmonicAt u z) {L : ℂ→ℂ}
    (hL : AnalyticOnNhd ℂ L (realRay 0)ᶜ)
    (hre : ∀z∈(realRay 0)ᶜ,(L z).re= -u z) {a b : ℂ}
    (hplus : Tendsto L (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a))
    (hminus : Tendsto L (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b)) :
    b-a=∮z in C(0,r),complexGreenDifferential u z := by
  have ho : IsOpen (realRay 0)ᶜ := (isClosed_realRay 0).isOpen_compl
  have hder : ∀s∈Ioo 0 (2*Real.pi),HasDerivAt (fun t=>L (circleMap 0 r t))
      (greenCircleCoefficient u r s) s := by
    intro s hs
    have hsCut := circleMap_avoids_positive_ray hr hs
    have hLs := (hL _ hsCut).differentiableAt
    have hcomp : HasDerivAt (fun t=>L (circleMap 0 r t))
        (deriv L (circleMap 0 r s)*deriv (circleMap 0 r) s) s := by
      convert! (hLs.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
        (hasDerivAt_circleMap 0 r s) using 1
      simp [mul_comm]
    have hD := deriv_eq_complexGreenDifferential_of_re_eq hLs (by
      filter_upwards [ho.mem_nhds hsCut] with z hz
      exact hre z hz)
    simpa only [greenCircleCoefficient,hD] using hcomp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (show (0 : ℝ)<2*Real.pi by positivity) hder
    ((continuous_greenCircleCoefficient hr.le hu).intervalIntegrable 0 (2*Real.pi))
    (hplus.comp (circleMap_tendsto_upper_at_zero hr))
    (hminus.comp (circleMap_tendsto_lower_at_two_pi hr))
  have hInt : (∫t in (0 : ℝ)..(2*Real.pi),greenCircleCoefficient u r t)=
      ∮z in C(0,r),complexGreenDifferential u z := by
    unfold circleIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [greenCircleCoefficient,smul_eq_mul,mul_comm]
  exact hFTC.symm.trans hInt

theorem exists_additive_slit_limits_and_period {u : ℂ→ℝ} {r : ℝ} (hr : 0<r)
    (hu : ∀z∈sphere (0 : ℂ) r,HarmonicAt u z) {L : ℂ→ℂ}
    (hL : AnalyticOnNhd ℂ L (realRay 0)ᶜ)
    (hre : ∀z∈(realRay 0)ᶜ,(L z).re= -u z) :
    ∃a b : ℂ,Tendsto L (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto L (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) ∧
      b-a=∮z in C(0,r),complexGreenDifferential u z := by
  have hrS : (r : ℂ)∈sphere (0 : ℂ) r := by
    simp only [mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  obtain ⟨a,b,hplus,hminus⟩ := exists_additive_slit_branch_limits (hu _ hrS) hL hre
  exact ⟨a,b,hplus,hminus,additive_slit_jump_eq_circleIntegral hr hu hL hre hplus hminus⟩

theorem half_exponential_additive_slit_jump {u : ℂ→ℝ} {r : ℝ} (hr : 0<r)
    (hu : ∀z∈sphere (0 : ℂ) r,HarmonicAt u z) {L : ℂ→ℂ}
    (hL : AnalyticOnNhd ℂ L (realRay 0)ᶜ)
    (hre : ∀z∈(realRay 0)ᶜ,(L z).re= -u z) {a b : ℂ}
    (hplus : Tendsto L (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a))
    (hminus : Tendsto L (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b)) :
    Complex.exp (b/2)=Complex.exp (a/2)*
      Complex.exp ((∮z in C(0,r),complexGreenDifferential u z)/2) := by
  have h := additive_slit_jump_eq_circleIntegral hr hu hL hre hplus hminus
  have hb : b=a+(∮z in C(0,r),complexGreenDifferential u z) := by rw [←h];ring
  rw [hb,add_div,Complex.exp_add]

#print axioms additive_slit_jump_eq_circleIntegral
#print axioms exists_additive_slit_limits_and_period
#print axioms half_exponential_additive_slit_jump

end Cantor.InverseSpectral.InfiniteAbel
