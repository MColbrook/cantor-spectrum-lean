module

public import Cantor.InverseSpectral.Realization.FiniteCombMapping
public import TauCeti.Analysis.Complex.Conformal.Reflection.Line
import all Mathlib.Basic.Complex.Basic

/-! # The genuine Pick lift of the finite spectral map

Compose the actual normalized quasimomentum with w² in the first quadrant,
then reflect across the imaginary axis. The actual boundary axis values
discharge Schwarz reflection. The result is a genuine holomorphic function
on the upper half-plane, with nonnegative imaginary part.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Complex Set TauCeti UpperHalfPlane
open scoped ComplexConjugate

theorem vertical_coord_im (z : ℂ) : (z/(-I)).im=z.re := by
  norm_num [Complex.div_im]

theorem vertical_reflection_argument (z : ℂ) : (-I)*conj (z/(-I))= -conj z := by
  apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]

theorem vertical_schwarzReflection (f : ℂ → ℂ) (z : ℂ) :
    lineSchwarzReflection 0 (-I) 0 I f z=
      if 0≤z.re then f z else -conj (f (-conj z)) := by
  by_cases hz : 0≤z.re
  · rw [if_pos hz]
    exact lineSchwarzReflection_of_coord_im_nonneg f (by simp) (by simp)
      (by simpa only [sub_zero,vertical_coord_im] using hz)
  · rw [if_neg hz,lineSchwarzReflection_of_coord_im_neg f
      (by simpa only [sub_zero,vertical_coord_im] using lt_of_not_ge hz)]
    simp only [sub_zero,zero_add]
    rw [vertical_reflection_argument]
    simp only [map_div₀,Complex.conj_I]
    field_simp

namespace Realization.FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

def finitePickLift : ℂ → ℂ :=
  lineSchwarzReflection 0 (-I) 0 I (fun w => D.finiteQuasimomentumExtension (w^2))

theorem finitePickLift_of_re_nonneg {w : ℂ} (hw : 0≤w.re) :
    D.finitePickLift w=D.finiteQuasimomentumExtension (w^2) := by
  rw [finitePickLift,vertical_schwarzReflection,if_pos hw]

theorem finitePickLift_of_re_neg {w : ℂ} (hw : w.re<0) :
    D.finitePickLift w= -conj (D.finiteQuasimomentumExtension ((-conj w)^2)) := by
  rw [finitePickLift,vertical_schwarzReflection,if_neg (not_le_of_gt hw)]

theorem finiteExtension_sq_re_zero {w : ℂ} (hw : w.re=0) :
    (D.finiteQuasimomentumExtension (w^2)).re=0 := by
  have heq : w^2=(-(w.im^2):ℝ) := by apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hw]
  rw [heq,D.finiteQuasimomentumExtension_ofReal]
  obtain ⟨r,hr,hval⟩ := D.finiteBoundary_negative_value (neg_nonpos.mpr (sq_nonneg w.im))
  rw [hval]
  simp

theorem differentiableOn_finitePickLift :
    DifferentiableOn ℂ D.finitePickLift upperHalfPlaneSet := by
  apply differentiableOn_lineSchwarzReflection_of_symmetric isOpen_upperHalfPlaneSet
  · intro w hw
    change 0<(0+(-I)*conj ((w-0)/(-I))).im
    simpa only [sub_zero,zero_add,vertical_reflection_argument,Complex.neg_im,Complex.conj_im,neg_neg] using (show 0<w.im from hw)
  · apply D.continuousOn_finiteQuasimomentumExtension.comp (continuous_pow 2).continuousOn
    intro w hw
    have hre : 0≤w.re := by simpa only [mem_setOf_eq,sub_zero,vertical_coord_im] using hw.2
    have him : 0<w.im := hw.1
    change 0≤(w^2).im
    simpa only [pow_two,Complex.mul_im] using add_nonneg (mul_nonneg hre him.le) (mul_nonneg him.le hre)
  · intro w hw
    have hre : 0<w.re := by simpa only [mem_setOf_eq,sub_zero,vertical_coord_im] using hw.2
    have him : 0<w.im := hw.1
    have hsq : 0<(w^2).im := by
      simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hre him) (mul_pos him hre)
    exact ((D.hasDerivAt_finiteQuasimomentumExtension hsq).comp w ((hasDerivAt_id w).pow 2)).differentiableAt.differentiableWithinAt
  · intro w hw hline
    have hre : w.re=0 := by simpa only [sub_zero,vertical_coord_im] using hline
    have hzero := D.finiteExtension_sq_re_zero hre
    simpa [Complex.div_im,hzero] using neg_eq_zero.mpr hzero

theorem finitePickLift_im_nonneg {w : ℂ} (hw : 0<w.im) : 0≤(D.finitePickLift w).im := by
  have hright (z : ℂ) (hz : 0<z.im) (hzre : 0≤z.re) :
      0≤(D.finiteQuasimomentumExtension (z^2)).im := by
    rcases eq_or_lt_of_le hzre with heq | hpos
    · have hsq : z^2=(-(z.im^2):ℝ) := by apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,←heq]
      rw [hsq,D.finiteQuasimomentumExtension_ofReal]
      obtain ⟨r,hr,hval⟩ := D.finiteBoundary_negative_value (neg_nonpos.mpr (sq_nonneg z.im))
      simpa [hval] using hr
    · have hsq : 0<(z^2).im := by
        simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hpos hz) (mul_pos hz hpos)
      exact (D.finiteQuasimomentumExtension_bijOn.mapsTo hsq).2.1.le
  by_cases hre : 0≤w.re
  · rw [D.finitePickLift_of_re_nonneg hre]
    exact hright w hw hre
  · rw [D.finitePickLift_of_re_neg (lt_of_not_ge hre),Complex.neg_im,Complex.conj_im,neg_neg]
    apply hright
    · simpa using hw
    · simpa using (le_of_not_ge hre : w.re≤0)

end Realization.FiniteGapData

#print axioms vertical_coord_im
#print axioms vertical_reflection_argument
#print axioms vertical_schwarzReflection
#print axioms Realization.FiniteGapData.finitePickLift_of_re_nonneg
#print axioms Realization.FiniteGapData.finitePickLift_of_re_neg
#print axioms Realization.FiniteGapData.finiteExtension_sq_re_zero
#print axioms Realization.FiniteGapData.differentiableOn_finitePickLift
#print axioms Realization.FiniteGapData.finitePickLift_im_nonneg

end Cantor.InverseSpectral
