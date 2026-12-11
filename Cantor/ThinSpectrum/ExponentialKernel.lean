module

public import Cantor.Operators.Domain
public import TauCeti.MeasureTheory.Integral.Exp.Decay
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual L² integral operators with exponentially dominated kernels

The norm estimate reuses the canonical Tau Ceti exponential Schur theorem,
commit 2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0 (Apache-2.0,
the Tau Ceti contributors). All integrals are actual Bochner integrals on ℝ.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open MeasureTheory Cantor.Operators

def kernelIntegral (k : ℝ × ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, k (x,y)*f y

theorem memLp_kernel_row {k : ℝ × ℝ → ℂ} {a C : ℝ}
    (hk : StronglyMeasurable k) (ha : 0 < a) (hC : 0 ≤ C)
    (hbound : ∀ x y, ‖k (x,y)‖ ≤ C*Real.exp (-(a*|x-y|))) (x : ℝ) :
    MemLp (fun y => k (x,y)) 2 volume := by
  have he := ((TauCeti.memLp_exp_neg_mul_abs ha 2).comp_measurePreserving
    (volume.measurePreserving_sub_left x)).const_mul C
  apply he.of_le (hk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    simpa only [Function.comp_apply,id_eq,Real.norm_of_nonneg (mul_nonneg hC (Real.exp_nonneg _))]
      using! hbound x y

theorem integrable_kernel_mul {k : ℝ × ℝ → ℂ} {a C : ℝ}
    (hk : StronglyMeasurable k) (ha : 0 < a) (hC : 0 ≤ C)
    (hbound : ∀ x y, ‖k (x,y)‖ ≤ C*Real.exp (-(a*|x-y|)))
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) (x : ℝ) :
    Integrable (fun y => k (x,y)*f y) volume :=
  memLp_one_iff_integrable.mp ((memLp_kernel_row hk ha hC hbound x).mul hf :
    MemLp (fun y => k (x,y)*f y) 1 volume)

theorem stronglyMeasurable_kernelIntegral {k : ℝ × ℝ → ℂ}
    (hk : StronglyMeasurable k) {f : ℝ → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (kernelIntegral k f) :=
  (hk.mul (hf.comp_measurable measurable_snd)).integral_prod_right'

theorem enorm_kernelIntegral_le {k : ℝ × ℝ → ℂ} {a C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x y, ‖k (x,y)‖ ≤ C*Real.exp (-(a*|x-y|)))
    (f : ℝ → ℂ) (x : ℝ) :
    ‖kernelIntegral k f x‖ₑ ≤
      ∫⁻ y : ℝ, ENNReal.ofReal (C*Real.exp (-(a*|x-y|)))*‖f y‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  calc
    ‖k (x,y)*f y‖ₑ = ENNReal.ofReal (‖k (x,y)‖*‖f y‖) := by
      rw [← ofReal_norm,norm_mul]
    _ ≤ ENNReal.ofReal ((C*Real.exp (-(a*|x-y|)))*‖f y‖) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbound x y) (norm_nonneg _))
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _)),ofReal_norm]

theorem eLpNorm_kernelIntegral_le {k : ℝ × ℝ → ℂ} {a C : ℝ}
    (hk : StronglyMeasurable k) (ha : 0 < a) (hC : 0 ≤ C)
    (hbound : ∀ x y, ‖k (x,y)‖ ≤ C*Real.exp (-(a*|x-y|)))
    {f : ℝ → ℂ} (hf : StronglyMeasurable f) :
    eLpNorm (kernelIntegral k f) 2 volume ≤ ENNReal.ofReal (2*C/a)*eLpNorm f 2 volume :=
  TauCeti.eLpNorm_le_of_enorm_le_lintegral_exp_neg_mul_abs ha C
    (stronglyMeasurable_kernelIntegral hk hf).aestronglyMeasurable hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (enorm_kernelIntegral_le hC hbound f)) (by norm_num)

theorem memLp_kernelIntegral {k : ℝ × ℝ → ℂ} {a C : ℝ}
    (hk : StronglyMeasurable k) (ha : 0 < a) (hC : 0 ≤ C)
    (hbound : ∀ x y, ‖k (x,y)‖ ≤ C*Real.exp (-(a*|x-y|)))
    (f : L2Space ℝ) : MemLp (kernelIntegral k f) 2 volume := by
  exact lt_of_le_of_lt (eLpNorm_kernelIntegral_le hk ha hC hbound (Lp.stronglyMeasurable f))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f))

#print axioms memLp_kernel_row
#print axioms integrable_kernel_mul
#print axioms eLpNorm_kernelIntegral_le
#print axioms memLp_kernelIntegral

end Cantor.ThinSpectrum
