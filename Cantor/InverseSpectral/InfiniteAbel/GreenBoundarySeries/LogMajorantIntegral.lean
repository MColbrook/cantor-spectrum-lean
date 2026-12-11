module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.LogarithmicBounds
public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.PoissonReproduction
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrability of the actual logarithmic Poisson boundary majorant

Mathlib's logarithm integrability includes its real zero. Translation,
absolute value and multiplication by the continuous Poisson kernel give
the required compact logarithmic majorant, without removing a positive
measure neighbourhood of the pole.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology ENNReal

theorem integrableOn_abs_log_distance_interval (p : ℝ) {R : ℝ} (hR : 0≤R) :
    IntegrableOn (fun x : ℝ=>|Real.log (|x-p|)|) (Icc (-R) R) volume := by
  have hi : IntervalIntegrable (fun x : ℝ=>Real.log (x-p)) volume (-R) R := by
    convert (intervalIntegral.intervalIntegrable_log' (a:= -R-p) (b:=R-p)).comp_sub_right p using 1 <;> ring
  have hiabs : IntervalIntegrable (fun x : ℝ=>|Real.log (|x-p|)|) volume (-R) R := by
    simpa only [Real.log_abs] using hi.abs
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R≤R)).mp hiabs

theorem integrable_poisson_logarithmic_majorant {z : ℂ} (hz : z∈upperHalfPlaneSet)
    (C p : ℝ) {R : ℝ} (hR : 0≤R) :
    Integrable (fun x : ℝ=>upperHalfPlanePoissonKernel z x*
      (C+(Icc (-R) R).indicator (fun t=>|Real.log (|t-p|)|) x)) volume := by
  classical
  have hk : Integrable (upperHalfPlanePoissonKernel z) volume :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  have hkc : Continuous (upperHalfPlanePoissonKernel z) := by
    have hne (x : ℝ) : (x : ℂ)-z≠0 := by
      intro heq
      have hi := congrArg Complex.im heq
      simp only [sub_im,ofReal_im,zero_im] at hi
      have hzi : 0<z.im := hz
      linarith
    have hden (x : ℝ) : Real.pi*Complex.normSq ((x : ℂ)-z)≠0 :=
      mul_ne_zero Real.pi_ne_zero (ne_of_gt (Complex.normSq_pos.mpr (hne x)))
    simp_rw [funext (upperHalfPlanePoissonKernel_eq z)]
    fun_prop (disch:=exact hden _)
  have hlog := integrableOn_abs_log_distance_interval p hR
  have hprod : IntegrableOn (fun x=>upperHalfPlanePoissonKernel z x*|Real.log (|x-p|)|)
      (Icc (-R) R) volume := by
    simpa only [mul_comm] using hlog.mul_continuousOn hkc.continuousOn isCompact_Icc
  have hind := (integrable_indicator_iff measurableSet_Icc).mpr hprod
  have hsum := (hk.mul_const C).add hind
  apply hsum.congr
  filter_upwards [] with x
  dsimp only [Pi.add_apply]
  rw [mul_add]
  by_cases hx : x∈Icc (-R) R
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx,mul_zero]

#print axioms integrableOn_abs_log_distance_interval
#print axioms integrable_poisson_logarithmic_majorant

end Cantor.InverseSpectral.InfiniteAbel
