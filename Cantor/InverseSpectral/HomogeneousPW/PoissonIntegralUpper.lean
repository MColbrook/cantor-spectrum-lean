module

public import Cantor.InverseSpectral.HomogeneousPW.BoundedPoissonBoundary

/-! # Integrating an actual finite Poisson boundary mass

The explicit positive Poisson kernel at `iy` is at most `1/(πy)`.
Consequently any actual nonnegative boundary density dominated by an
integrable majorant gives the required uniform bound after multiplication
by `y`. All integrability and almost-everywhere comparisons are retained.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti

theorem poisson_kernel_imaginary_upper {y : ℝ} (hy : 0<y) (x : ℝ) :
    upperHalfPlanePoissonKernel ((y:ℂ)*I) x≤1/(Real.pi*y) := by
  rw [upperHalfPlanePoissonKernel_eq]
  have hnorm : normSq ((x:ℂ)-(y:ℂ)*I)=x^2+y^2 := by simp [Complex.normSq_apply];ring
  rw [hnorm]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,
    Complex.I_re,mul_zero,add_zero]
  apply (div_le_div_iff₀ (by positivity : 0<Real.pi*(x^2+y^2)) (by positivity : 0<Real.pi*y)).mpr
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg x)]

theorem poisson_integral_mul_height_le {w q : ℝ→ℝ} (hwm : Measurable w)
    {L : ℝ} (hwb : ∀x,|w x|≤L) (hq : Integrable q) (hq0 : ∀x,0≤q x)
    (hwn : ∀ᵐx:ℝ,0≤w x) (hwq : ∀ᵐx:ℝ,w x≤q x) {y : ℝ} (hy : 0<y) :
    y*(∫x:ℝ,upperHalfPlanePoissonKernel ((y:ℂ)*I) x*w x)≤(∫x:ℝ,q x)/Real.pi := by
  have him : 0≤((y:ℂ)*I).im:=by simpa using hy.le
  have hkw : Integrable (fun x=>upperHalfPlanePoissonKernel ((y:ℂ)*I) x*w x):=
    (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel _).mul_bdd
      hwm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using hwb x))
  have hkbound (x : ℝ) : ‖upperHalfPlanePoissonKernel ((y:ℂ)*I) x‖≤1/(Real.pi*y) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (upperHalfPlanePoissonKernel_nonneg him x)]
    exact poisson_kernel_imaginary_upper hy x
  have hkq : Integrable (fun x=>upperHalfPlanePoissonKernel ((y:ℂ)*I) x*q x) := by
    simpa only [mul_comm] using hq.mul_bdd (measurable_upperHalfPlanePoissonKernel _).aestronglyMeasurable
      (Filter.Eventually.of_forall hkbound)
  have hle : (∫x:ℝ,upperHalfPlanePoissonKernel ((y:ℂ)*I) x*w x)≤
      (1/(Real.pi*y))*(∫x:ℝ,q x) := by
    calc
      _≤∫x:ℝ,upperHalfPlanePoissonKernel ((y:ℂ)*I) x*q x:=
        integral_mono_ae hkw hkq (hwq.mono (fun x hx=>mul_le_mul_of_nonneg_left hx (upperHalfPlanePoissonKernel_nonneg him x)))
      _≤∫x:ℝ,(1/(Real.pi*y))*q x:=integral_mono hkq (hq.const_mul _) (fun x=>
        mul_le_mul_of_nonneg_right (poisson_kernel_imaginary_upper hy x) (hq0 x))
      _=_:=integral_const_mul _ _
  calc
    _≤y*((1/(Real.pi*y))*(∫x:ℝ,q x)):=mul_le_mul_of_nonneg_left hle hy.le
    _=_:=by field_simp

#print axioms poisson_kernel_imaginary_upper
#print axioms poisson_integral_mul_height_le

end Cantor.InverseSpectral.HomogeneousPW
