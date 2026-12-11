module

public import Cantor.InverseSpectral.Realization.FiniteExtension
public import TauCeti.Analysis.Complex.Conformal.Reflection.Line
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import all Mathlib.Basic.Complex.Basic

/-! # Genuine even imaginary Schwarz reflection

Folding the argument into the closed upper half-plane gives a continuous
real function. On every symmetric open region with constant real boundary
values it is the imaginary part of a genuine holomorphic Schwarz
reflection, and is therefore harmonic. This supplies actual finite Martin
functions rather than assuming a harmonic extension.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Set TauCeti UpperHalfPlane InnerProductSpace
open scoped ComplexConjugate

def upperFold (z : ℂ) : ℂ := (z.re:ℂ)+Complex.ofReal |z.im| * I

def evenImaginaryExtension (f : ℂ→ℂ) (z : ℂ) : ℝ := (f (upperFold z)).im

theorem continuous_upperFold : Continuous upperFold :=
  (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp Complex.continuous_im.abs).mul continuous_const)

theorem upperFold_im_nonneg (z : ℂ) : 0≤(upperFold z).im := by
  simpa [upperFold] using abs_nonneg z.im

theorem upperFold_of_im_nonneg {z : ℂ} (hz : 0≤z.im) : upperFold z=z := by
  rw [upperFold,abs_of_nonneg hz]
  exact Complex.re_add_im z

theorem upperFold_of_im_nonpos {z : ℂ} (hz : z.im≤0) : upperFold z=conj z := by
  apply Complex.ext <;> simp [upperFold,abs_of_nonpos hz]

theorem continuous_evenImaginaryExtension {f : ℂ→ℂ}
    (hf : ContinuousOn f {z : ℂ | 0≤z.im}) : Continuous (evenImaginaryExtension f) := by
  have hcomp : Continuous (fun z => f (upperFold z)) :=
    hf.comp_continuous continuous_upperFold upperFold_im_nonneg
  exact Complex.continuous_im.comp hcomp

theorem lineSchwarzReflection_im_eq_even (f : ℂ→ℂ) (u : ℝ) (z : ℂ) :
    (lineSchwarzReflection 0 1 (u:ℂ) I f z).im=evenImaginaryExtension f z := by
  by_cases hz : 0≤z.im
  · rw [lineSchwarzReflection_of_coord_im_nonneg f (by simp) (by simp)
      (by simpa only [sub_zero,div_one] using hz)]
    simp only [evenImaginaryExtension,upperFold_of_im_nonneg hz]
  · rw [lineSchwarzReflection_of_coord_im_neg f
      (by simpa only [sub_zero,div_one] using lt_of_not_ge hz)]
    simp only [evenImaginaryExtension,upperFold_of_im_nonpos (le_of_not_ge hz),sub_zero,div_one,
      zero_add,one_mul]
    norm_num [Complex.add_im,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.sub_im,
      Complex.sub_re,Complex.conj_im,Complex.conj_re]

theorem harmonicOnNhd_evenImaginaryExtension {f : ℂ→ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsym : MapsTo conj Ω Ω) (hf : ContinuousOn f {z : ℂ | 0≤z.im})
    (hd : DifferentiableOn ℂ f upperHalfPlaneSet) {u : ℝ}
    (hline : ∀z∈Ω, z.im=0 → (f z).re=u) :
    HarmonicOnNhd (evenImaginaryExtension f) Ω := by
  have hreflect : DifferentiableOn ℂ (lineSchwarzReflection 0 1 (u:ℂ) I f) Ω := by
    apply differentiableOn_lineSchwarzReflection_of_symmetric hΩ
    · intro z hz
      simpa only [sub_zero,div_one,zero_add,one_mul] using hsym hz
    · exact hf.mono (fun z hz => by simpa only [sub_zero,div_one,mem_ofPred_eq] using hz.2)
    · exact hd.mono (fun z hz => by simpa only [sub_zero,div_one,mem_ofPred_eq] using hz.2)
    · intro z hz hzim
      have him : z.im=0 := by simpa only [sub_zero,div_one] using hzim
      have hre := hline z hz him
      norm_num [Complex.div_im,Complex.sub_re,hre]
  intro z hz
  simpa only [lineSchwarzReflection_im_eq_even] using
    ((hreflect.analyticOnNhd hΩ) z hz).harmonicAt_im

#print axioms continuous_upperFold
#print axioms upperFold_im_nonneg
#print axioms upperFold_of_im_nonneg
#print axioms upperFold_of_im_nonpos
#print axioms continuous_evenImaginaryExtension
#print axioms lineSchwarzReflection_im_eq_even
#print axioms harmonicOnNhd_evenImaginaryExtension

end Cantor.InverseSpectral.Realization.Boundary
