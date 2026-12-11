module

public import Cantor.InverseSpectral.IntervalCauchyDerivative
public import Cantor.InverseSpectral.HalfLineCauchy
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Exact logarithmic primitives of the actual endpoint phase integrals

The real subtraction term is retained explicitly. In particular its
normalizing constant is proved, rather than discarded in a formal product.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.EndpointProduct

open Complex MeasureTheory Set TauCeti Filter Topology
open Cantor.InverseSpectral.Realization

def realSubtractionPrimitive (t : ℝ) : ℝ := Real.log (1+t^2)/2

theorem hasDerivAt_realSubtractionPrimitive (t : ℝ) :
    HasDerivAt realSubtractionPrimitive (t/(1+t^2)) t := by
  have h := (((hasDerivAt_id t).pow 2).const_add 1).log (by positivity : 1+t^2≠0)
  convert h.div_const 2 using 1
  · funext x
    rfl
  · dsimp
    field_simp

def intervalPrimitive (z : ℂ) (t : ℝ) : ℂ :=
  Complex.log ((t:ℂ)-z)-(realSubtractionPrimitive t:ℂ)

theorem hasDerivAt_intervalPrimitive {z : ℂ} (hz : 0<z.im) (t : ℝ) :
    HasDerivAt (intervalPrimitive z) (subtractedResolventKernel z t) t := by
  have hbase : HasDerivAt (fun s : ℝ=>(s:ℂ)-z) 1 t := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
      Complex.ofRealCLM.hasDerivAt.sub_const z
  have hslit : (t:ℂ)-z∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))
  convert (hbase.clog_real hslit).sub (hasDerivAt_realSubtractionPrimitive t).ofReal_comp using 1
  · rfl
  · simp only [subtractedResolventKernel_def,one_div,Complex.ofReal_div,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]

theorem intervalKreinLog_eq_log {a b : ℝ} (hab : a≤b) {z : ℂ} (hz : 0<z.im) :
    intervalKreinLog a b z=Complex.log ((b:ℂ)-z)-Complex.log ((a:ℂ)-z)-
      ((realSubtractionPrimitive b-realSubtractionPrimitive a:ℝ):ℂ) := by
  have hcont : Continuous (subtractedResolventKernel z) := by
    have hker : subtractedResolventKernel z=(fun t : ℝ=>((t:ℂ)-z)⁻¹-(t:ℂ)/(1+(t:ℂ)^2)) :=
      funext (subtractedResolventKernel_def z)
    rw [hker]
    change Continuous (fun t : ℝ=>((t:ℂ)-z)⁻¹-(t:ℂ)/(1+(t:ℂ)^2))
    exact (continuous_inverse_real_sub_complex hz.ne').sub continuous_kreinSubtraction
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>hasDerivAt_intervalPrimitive hz t) (hcont.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo] at h
  rw [intervalKreinLog,h]
  simp only [intervalPrimitive,Complex.ofReal_sub]
  ring

theorem halfLineKreinLog_I : halfLineKreinLog I=((Real.pi/2:ℝ):ℂ)*I := by
  simp only [halfLineKreinLog,subtractedResolventKernel_I,integral_const_mul,
    integral_complex_ofReal,integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero]
  ring

theorem hasDerivAt_neg_log_neg {z : ℂ} (hz : 0<z.im) :
    HasDerivAt (fun w : ℂ=> -Complex.log (-w)) (-z⁻¹) z := by
  have hslit : -z∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))
  simpa using! ((hasDerivAt_id z).neg.clog hslit).neg

theorem halfLineKreinLog_eq_neg_log {z : ℂ} (hz : 0<z.im) :
    halfLineKreinLog z= -Complex.log (-z) := by
  have hH : DifferentiableOn ℂ halfLineKreinLog UpperHalfPlane.upperHalfPlaneSet :=
    fun w hw=>(hasDerivAt_halfLineKreinLog hw.ne').differentiableAt.differentiableWithinAt
  have hL : DifferentiableOn ℂ (fun w : ℂ=> -Complex.log (-w)) UpperHalfPlane.upperHalfPlaneSet :=
    fun w hw=>(hasDerivAt_neg_log_neg hw).differentiableAt.differentiableWithinAt
  have hd : EqOn (deriv halfLineKreinLog) (deriv (fun w : ℂ=> -Complex.log (-w)))
      UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    rw [(hasDerivAt_halfLineKreinLog hw.ne').deriv,(hasDerivAt_neg_log_neg hw).deriv]
  have hi : halfLineKreinLog I= -Complex.log (-I) := by
    rw [halfLineKreinLog_I,Complex.log_neg_I]
    push_cast
    ring
  exact UpperHalfPlane.isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq
    (convex_halfSpace_im_gt 0).isPreconnected hH hL hd (by simp) hi hz

#print axioms intervalKreinLog_eq_log
#print axioms halfLineKreinLog_eq_neg_log

end Cantor.InverseSpectral.EndpointProduct
