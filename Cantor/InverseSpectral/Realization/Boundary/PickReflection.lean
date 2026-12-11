module

public import Cantor.InverseSpectral.Realization.Boundary.PickVerticalMonotonicity
import all Mathlib.Basic.Complex.Basic

/-! # Reflection and horizontal order of the actual finite Pick lifts

Schwarz reflection gives the exact odd-conjugate symmetry. The previously
proved positive real derivative in the first quadrant gives horizontal
order there; reflection extends this order to the whole upper half-plane.
The derivative mean-value theorem used here is Mathlib's kernel theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set UpperHalfPlane
open scoped ComplexConjugate

variable {N : ℕ} (D : FiniteGapData N)

theorem finitePickLift_reflection (w : ℂ) :
    D.finitePickLift (-conj w)= -conj (D.finitePickLift w) := by
  rcases lt_trichotomy w.re 0 with hw | hw | hw
  · rw [D.finitePickLift_of_re_neg hw,
      D.finitePickLift_of_re_nonneg (by simpa using hw.le)]
    simp
  · have href : -conj w=w := by apply Complex.ext <;> simp [hw]
    rw [href,D.finitePickLift_of_re_nonneg hw.ge]
    have hre := D.finiteExtension_sq_re_zero hw
    apply Complex.ext <;> simp [hre]
  · rw [D.finitePickLift_of_re_nonneg hw.le,
      D.finitePickLift_of_re_neg (by simpa using hw)]
    simp

theorem finitePickLift_re_pos_of_quadrant {w : ℂ} (hre : 0<w.re) (him : 0<w.im) :
    0<(D.finitePickLift w).re := by
  rw [D.finitePickLift_of_re_nonneg hre.le]
  have hsq : 0<(w^2).im := by
    simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hre him) (mul_pos him hre)
  exact (D.finiteQuasimomentumExtension_bijOn.mapsTo hsq).1

theorem monotoneOn_horizontalPickReal {y : ℝ} (hy : 0<y) :
    MonotoneOn (fun x : ℝ => (D.finitePickLift ((x:ℂ)+(y:ℂ)*I)).re) (Ioi 0) := by
  have hd (x : ℝ) : HasDerivAt
      (fun t : ℝ => (D.finitePickLift ((t:ℂ)+(y:ℂ)*I)).re)
      (deriv D.finitePickLift ((x:ℂ)+(y:ℂ)*I)).re x := by
    have hz : (x:ℂ)+(y:ℂ)*I∈upperHalfPlaneSet := by simpa using hy
    have hf := (D.differentiableOn_finitePickLift.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
    simpa only [mul_one,Function.comp_def,id_eq] using
      (hf.comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).add_const ((y:ℂ)*I))).real_of_complex
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro x hx
    exact (hd x).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x).deriv]
    exact (D.finitePickLift_deriv_re_pos (by simpa using interior_subset hx)
      (by simpa using hy)).le

theorem monotone_horizontalPickReal {y : ℝ} (hy : 0<y) :
    Monotone (fun x : ℝ => (D.finitePickLift ((x:ℂ)+(y:ℂ)*I)).re) := by
  let f : ℝ→ℝ := fun x => (D.finitePickLift ((x:ℂ)+(y:ℂ)*I)).re
  have hzero : f 0=0 := by simpa [f] using D.finitePickLift_imaginary_re_zero y
  have hodd (x : ℝ) : f (-x)= -f x := by
    have heq : ((-x:ℝ):ℂ)+(y:ℂ)*I= -conj ((x:ℂ)+(y:ℂ)*I) := by
      apply Complex.ext <;> simp
    change (D.finitePickLift (((-x:ℝ):ℂ)+(y:ℂ)*I)).re= -_
    rw [heq,D.finitePickLift_reflection]
    simp [f]
  have hnonneg {x : ℝ} (hx : 0≤x) : 0≤f x := by
    rcases eq_or_lt_of_le hx with hx | hx
    · simp only [←hx,hzero,le_refl]
    · exact (D.finitePickLift_re_pos_of_quadrant (by simpa using hx) (by simpa using hy)).le
  have hmono : MonotoneOn f (Ici 0) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha with ha | ha
    · simpa only [←ha,hzero] using hnonneg hb
    · exact D.monotoneOn_horizontalPickReal hy ha (ha.trans_le hab) hab
  intro a b hab
  change f a≤f b
  by_cases ha : 0≤a
  · exact hmono ha (ha.trans hab) hab
  · by_cases hb : 0≤b
    · have hna := hnonneg (neg_nonneg.mpr (le_of_not_ge ha))
      rw [hodd] at hna
      linarith [hnonneg hb]
    · have hm := hmono (neg_nonneg.mpr (le_of_not_ge hb))
        (neg_nonneg.mpr (le_of_not_ge ha)) (neg_le_neg hab)
      rw [hodd,hodd] at hm
      linarith

#print axioms finitePickLift_reflection
#print axioms finitePickLift_re_pos_of_quadrant
#print axioms monotoneOn_horizontalPickReal
#print axioms monotone_horizontalPickReal

end Cantor.InverseSpectral.Realization.FiniteGapData
