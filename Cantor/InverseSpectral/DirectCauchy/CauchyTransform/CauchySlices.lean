module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.PoissonHilbert
public import Cantor.InverseSpectral.DirectCauchy.L1CauchyKernel
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Contraction

/-! # Literal Cauchy slices as Poisson and conjugate-Poisson convolutions

The real density is used as the integrable convolution kernel. It is not
assumed square integrable. The two fixed positive-height kernels are in L2,
so canonical quadratic convolution and its Hilbert commutation apply.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti ContinuousLinearMap
open scoped FourierTransform Real ENNReal Convolution

def densityCauchyIntegral (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫t : ℝ,(w t:ℂ)/((t:ℂ)-z)

theorem centered_poissonKernel (y x : ℝ) :
    upperHalfPlanePoissonKernel ((y:ℂ)*I) x=y/(Real.pi*(x^2+y^2)) := by
  simpa only [ofReal_zero,zero_add,sub_zero] using
    upperHalfPlanePoissonKernel_add_mul_I_eq 0 y x

theorem norm_conjugatePoissonKernel_le {y : ℝ} (hy : 0<y) (x : ℝ) :
    ‖conjugatePoissonKernel y x‖≤(Real.pi*y)⁻¹ := by
  rw [conjugatePoissonKernel,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0<Real.pi*(x^2+y^2))]
  apply (div_le_iff₀ (by positivity : 0<Real.pi*(x^2+y^2))).mpr
  rw [←div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : 0<Real.pi*y)).mpr
  have habs : |x|^2=x^2 := sq_abs x
  have hxy : |x| * y≤x^2+y^2 := by nlinarith [sq_nonneg (|x|-y)]
  calc
    |x| * (Real.pi*y)=Real.pi*(|x| * y) := by ring
    _≤Real.pi*(x^2+y^2) := mul_le_mul_of_nonneg_left hxy Real.pi_pos.le

theorem norm_centeredPoissonKernel_le {y : ℝ} (hy : 0<y) (x : ℝ) :
    ‖(upperHalfPlanePoissonKernel ((y:ℂ)*I) x:ℂ)‖≤(Real.pi*y)⁻¹ := by
  rw [centered_poissonKernel,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0<y/(Real.pi*(x^2+y^2)))]
  rw [div_le_iff₀ (by positivity : 0<Real.pi*(x^2+y^2))]
  rw [←div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : 0<Real.pi*y)).mpr
  nlinarith [sq_nonneg x,Real.pi_pos]

theorem cauchyKernel_eq_conjugate_add_poisson {y : ℝ} (hy : 0<y) (x t : ℝ) :
    ((t:ℂ)-((x:ℂ)+y*I))⁻¹=
      -(Real.pi:ℂ)*conjugatePoissonKernel y (x-t)+
        (I*Real.pi)*(upperHalfPlanePoissonKernel ((y:ℂ)*I) (x-t):ℂ) := by
  rw [centered_poissonKernel,conjugatePoissonKernel]
  have hden : (x-t)^2+y^2≠0 := by positivity
  have hden' : ((x:ℂ)-t)^2+(y:ℂ)^2≠0 := by exact_mod_cast hden
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : (t:ℂ)-((x:ℂ)+y*I)≠0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [sub_im,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,zero_sub,zero_im] at hi
    exact hy.ne' (neg_eq_zero.mp hi)
  push_cast
  apply (mul_left_cancel₀ hne)
  rw [mul_inv_cancel₀ hne]
  field_simp [hpi,hden']
  linear_combination ((y:ℂ)^2)*I_sq

theorem convolution_density_poisson_eq (w : ℝ → ℝ) (y x : ℝ) :
    (w ⋆[lsmul ℝ ℝ,volume]
      (fun t : ℝ => (upperHalfPlanePoissonKernel ((y:ℂ)*I) t:ℂ))) x=
      upperHalfPlanePoissonIntegralFun (fun t => (w t:ℂ)) ((x:ℂ)+y*I) := by
  rw [convolution_def,upperHalfPlanePoissonIntegralFun_def]
  apply integral_congr_ae
  filter_upwards with t
  rw [lsmul_apply,Complex.real_smul,Complex.real_smul,centered_poissonKernel,
    upperHalfPlanePoissonKernel_add_mul_I_eq]
  have hs : (t-x)^2=(x-t)^2 := by ring
  rw [hs]
  ring

theorem densityCauchyIntegral_slice {w : ℝ → ℝ} (hw : Integrable w volume)
    {y : ℝ} (hy : 0<y) (x : ℝ) :
    densityCauchyIntegral w ((x:ℂ)+y*I)=
      -(Real.pi:ℂ)*(w ⋆[lsmul ℝ ℝ,volume] conjugatePoissonKernel y) x+
        (I*Real.pi)*upperHalfPlanePoissonIntegralFun (fun t => (w t:ℂ)) ((x:ℂ)+y*I) := by
  have hq : Integrable (fun t : ℝ => (w t:ℂ)*conjugatePoissonKernel y (x-t)) := by
    have hm : Measurable (fun t : ℝ => (x-t)/(Real.pi*((x-t)^2+y^2))) := by fun_prop
    exact hw.ofReal.mul_bdd
      ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable)
      (.of_forall fun t => norm_conjugatePoissonKernel_le hy (x-t))
  have hp : Integrable (fun t : ℝ => (w t:ℂ)*
      (upperHalfPlanePoissonKernel ((y:ℂ)*I) (x-t):ℂ)) := by
    exact hw.ofReal.mul_bdd
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_upperHalfPlanePoissonKernel ((y:ℂ)*I)).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (.of_forall fun t => norm_centeredPoissonKernel_le hy (x-t))
  rw [←convolution_density_poisson_eq w y x]
  simp only [densityCauchyIntegral,convolution_def,lsmul_apply,Complex.real_smul]
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hq.const_mul _) (hp.const_mul _)]
  apply integral_congr_ae
  filter_upwards with t
  rw [div_eq_mul_inv,cauchyKernel_eq_conjugate_add_poisson hy]
  ring

#print axioms centered_poissonKernel
#print axioms norm_conjugatePoissonKernel_le
#print axioms norm_centeredPoissonKernel_le
#print axioms cauchyKernel_eq_conjugate_add_poisson
#print axioms convolution_density_poisson_eq
#print axioms densityCauchyIntegral_slice

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
