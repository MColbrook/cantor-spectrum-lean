module

public import Cantor.Operators.RaySquareRoot
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Analytic.Constructions

/-! # The genuine square-root chart cut along the nonnegative spectral ray

Multiplying the actual principal root of -z by i gives the branch
mapping the complement of the nonnegative ray into the upper half-plane.
It is analytic through the negative real axis and takes -1 to i. This
is the correct chart for Green normalization at physical point -1.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set UpperHalfPlane
open Cantor.Operators

theorem rayRoot_re_pos_of_not_mem_realRay {B : ℝ} {z : ℂ} (hz : z ∉ realRay B) :
    0 < (rayRoot B z).re := by
  apply lt_of_le_of_ne (rayRoot_re_nonneg B z)
  intro heq
  have hzero : (rayRoot B z).re = 0 := heq.symm
  have hre := congrArg Complex.re (rayRoot_sq B z)
  have him := congrArg Complex.im (rayRoot_sq B z)
  rw [pow_two] at hre him
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, hzero,
    zero_mul, mul_zero, zero_add] at hre him
  apply hz
  exact ⟨by linarith, by nlinarith [sq_nonneg (rayRoot B z).im]⟩

def upperSlitRoot (z : ℂ) : ℂ := I*rayRoot 0 z

theorem upperSlitRoot_sq (z : ℂ) : (upperSlitRoot z)^2 = z := by
  rw [upperSlitRoot, mul_pow, Complex.I_sq, rayRoot_sq]
  simp

theorem analyticAt_upperSlitRoot {z : ℂ} (hz : z ∉ realRay 0) : AnalyticAt ℂ upperSlitRoot z :=
  analyticAt_const.mul (analyticAt_rayRoot hz)

theorem upperSlitRoot_mem_upper {z : ℂ} (hz : z ∉ realRay 0) : upperSlitRoot z ∈ upperHalfPlaneSet := by
  change 0 < (I*rayRoot 0 z).im
  rw [Complex.I_mul_im]
  exact rayRoot_re_pos_of_not_mem_realRay hz

theorem upperSlitRoot_negative_one : upperSlitRoot (-1) = I := by
  simp [upperSlitRoot, rayRoot]

theorem upper_square_not_mem_realRay {w : ℂ} (hw : w ∈ upperHalfPlaneSet) : w^2 ∉ realRay 0 := by
  intro h
  have him : (w^2).im = 0 := h.1
  have hre : 0 ≤ (w^2).re := h.2
  have hwim : 0 < w.im := hw
  simp only [pow_two, Complex.mul_im, Complex.mul_re] at him hre
  have hwre : w.re = 0 := by nlinarith
  rw [hwre] at hre
  nlinarith

#print axioms rayRoot_re_pos_of_not_mem_realRay
#print axioms upperSlitRoot_sq
#print axioms analyticAt_upperSlitRoot
#print axioms upperSlitRoot_mem_upper
#print axioms upperSlitRoot_negative_one
#print axioms upper_square_not_mem_realRay

end Cantor.InverseSpectral.InfiniteAbel
