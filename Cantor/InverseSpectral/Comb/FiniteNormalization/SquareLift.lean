module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.ExteriorBoundary
public import Cantor.InverseSpectral.FinitePickLift

/-! # The genuine Pick lift of an arbitrary finite-comb map

This generalizes the reflected-square construction in `FinitePickLift`.
The boundary-axis premise of that earlier construction is now discharged
by the actual finite-comb orientation theorem. The affine reflection
identities and the Schwarz reflection principle are reused with credit
to that source and the pinned Tau Ceti library.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology ComplexConjugate

def squarePickLift (F : ℂ → ℂ) : ℂ → ℂ :=
  lineSchwarzReflection 0 (-I) 0 I (fun w => F (w^2))

theorem squarePickLift_of_re_nonneg (F : ℂ → ℂ) {w : ℂ} (hw : 0 ≤ w.re) :
    squarePickLift F w = F (w^2) := by
  rw [squarePickLift,vertical_schwarzReflection,if_pos hw]

theorem squarePickLift_of_re_neg (F : ℂ → ℂ) {w : ℂ} (hw : w.re < 0) :
    squarePickLift F w = -conj (F ((-conj w)^2)) := by
  rw [squarePickLift,vertical_schwarzReflection,if_neg (not_le_of_gt hw)]

namespace Data

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem square_argument_axis_re_zero {F : ℂ → ℂ}
    (haxis : ∀ x : ℝ, x ≤ 0 → (F (x:ℂ)).re = 0)
    {w : ℂ} (hw : w.re = 0) : (F (w^2)).re = 0 := by
  have heq : w^2 = (-(w.im^2):ℝ) := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hw]
  rw [heq]
  exact haxis _ (neg_nonpos.mpr (sq_nonneg _))

theorem differentiableOn_squarePickLift {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    DifferentiableOn ℂ (squarePickLift F) upperHalfPlaneSet := by
  have haxis := (D.real_boundary_axes hFc hFd hFU hF0 hFinf).1
  apply differentiableOn_lineSchwarzReflection_of_symmetric isOpen_upperHalfPlaneSet
  · intro w hw
    change 0 < (0+(-I)*conj ((w-0)/(-I))).im
    simpa only [sub_zero,zero_add,vertical_reflection_argument,Complex.neg_im,
      Complex.conj_im,neg_neg] using (show 0 < w.im from hw)
  · apply hFc.comp (continuous_pow 2).continuousOn
    intro w hw
    have hre : 0 ≤ w.re := by
      simpa only [mem_setOf_eq,sub_zero,vertical_coord_im] using hw.2
    have him : 0 < w.im := hw.1
    change 0 ≤ (w^2).im
    simpa only [pow_two,Complex.mul_im] using
      add_nonneg (mul_nonneg hre him.le) (mul_nonneg him.le hre)
  · apply hFd.comp (differentiable_id.pow 2).differentiableOn
    intro w hw
    have hre : 0 < w.re := by
      simpa only [mem_setOf_eq,sub_zero,vertical_coord_im] using hw.2
    have him : 0 < w.im := hw.1
    change 0 < (w^2).im
    simpa only [pow_two,Complex.mul_im] using
      add_pos (mul_pos hre him) (mul_pos him hre)
  · intro w hw hline
    have hre : w.re = 0 := by simpa only [sub_zero,vertical_coord_im] using hline
    have hzero := square_argument_axis_re_zero haxis hre
    simpa [Complex.div_im,hzero] using neg_eq_zero.mpr hzero

theorem squarePickLift_im_nonneg {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFU : BijOn F upperHalfPlaneSet D.domain) {w : ℂ} (hw : 0 < w.im) :
    0 ≤ (squarePickLift F w).im := by
  have hright (z : ℂ) (hz : 0 < z.im) (hzre : 0 ≤ z.re) : 0 ≤ (F (z^2)).im := by
    have hsq : 0 ≤ (z^2).im := by
      simpa only [pow_two,Complex.mul_im] using
        add_nonneg (mul_nonneg hzre hz.le) (mul_nonneg hz.le hzre)
    have hcl := D.mapsTo_closed_halfplane_closure hFc hFU hsq
    rw [D.closure_domain] at hcl
    exact hcl.2
  by_cases hre : 0 ≤ w.re
  · rw [squarePickLift_of_re_nonneg F hre]
    exact hright w hw hre
  · rw [squarePickLift_of_re_neg F (lt_of_not_ge hre),Complex.neg_im,Complex.conj_im,neg_neg]
    apply hright
    · simpa using hw
    · simpa using (le_of_not_ge hre : w.re ≤ 0)

theorem squarePickLift_imaginary_re_zero {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) (y : ℝ) :
    (squarePickLift F ((y:ℂ)*I)).re = 0 := by
  rw [squarePickLift_of_re_nonneg F (by simp)]
  exact square_argument_axis_re_zero (D.real_boundary_axes hFc hFd hFU hF0 hFinf).1 (by simp)

end Data

#print axioms squarePickLift_of_re_nonneg
#print axioms squarePickLift_of_re_neg
#print axioms Data.square_argument_axis_re_zero
#print axioms Data.differentiableOn_squarePickLift
#print axioms Data.squarePickLift_im_nonneg
#print axioms Data.squarePickLift_imaginary_re_zero

end Cantor.InverseSpectral.Comb
