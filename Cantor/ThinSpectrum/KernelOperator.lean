module

public import Cantor.ThinSpectrum.ExponentialKernel

/-! # The bounded operator defined by an actual exponentially bounded kernel -/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open MeasureTheory Cantor.Operators

variable {k : ℝ × ℝ → ℂ} {a C : ℝ}
  (hk : StronglyMeasurable k) (ha : 0 < a) (hC : 0 ≤ C)
  (hbound : ∀ x y, ‖k (x,y)‖ ≤ C*Real.exp (-(a*|x-y|)))

def exponentialKernelLinearMap : L2Space ℝ →ₗ[ℂ] L2Space ℝ where
  toFun f := (memLp_kernelIntegral hk ha hC hbound f).toLp (kernelIntegral k f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_kernelIntegral hk ha hC hbound (f+g)),
      MemLp.coeFn_toLp (memLp_kernelIntegral hk ha hC hbound f),
      MemLp.coeFn_toLp (memLp_kernelIntegral hk ha hC hbound g),
      Lp.coeFn_add
        ((memLp_kernelIntegral hk ha hC hbound f).toLp (kernelIntegral k f))
        ((memLp_kernelIntegral hk ha hC hbound g).toLp (kernelIntegral k g))]
      with x hsum hf hg hadd
    rw [hsum,hadd]
    change (∫ y : ℝ, k (x,y)*(f+g) y)=_
    calc
      _ = ∫ y : ℝ, k (x,y)*f y+k (x,y)*g y := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy,Pi.add_apply,mul_add]
      _ = _ := by
        rw [integral_add (integrable_kernel_mul hk ha hC hbound (Lp.memLp f) x)
          (integrable_kernel_mul hk ha hC hbound (Lp.memLp g) x)]
        simpa only [kernelIntegral,Pi.add_apply] using! congrArg₂ (·+·) hf.symm hg.symm
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_kernelIntegral hk ha hC hbound (c • f)),
      MemLp.coeFn_toLp (memLp_kernelIntegral hk ha hC hbound f),
      Lp.coeFn_smul c ((memLp_kernelIntegral hk ha hC hbound f).toLp (kernelIntegral k f))]
      with x hcf hf hsmul
    simp only [RingHom.id_apply]
    rw [hcf,hsmul]
    change (∫ y : ℝ, k (x,y)*(c • f) y)=_
    calc
      _ = ∫ y : ℝ, c*(k (x,y)*f y) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by
        rw [integral_const_mul]
        simpa only [kernelIntegral,Pi.smul_apply,smul_eq_mul] using! congrArg (c*·) hf.symm

theorem exponentialKernelLinearMap_norm_le (f : L2Space ℝ) :
    ‖exponentialKernelLinearMap hk ha hC hbound f‖ ≤ (2*C/a)*‖f‖ := by
  change ‖(memLp_kernelIntegral hk ha hC hbound f).toLp (kernelIntegral k f)‖ ≤ _
  rw [Lp.norm_toLp]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (eLpNorm_kernelIntegral_le hk ha hC hbound (Lp.stronglyMeasurable f))
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*C/a),
    ← Lp.norm_def] using h

def exponentialKernelOperator : L2Space ℝ →L[ℂ] L2Space ℝ :=
  (exponentialKernelLinearMap hk ha hC hbound).mkContinuous (2*C/a)
    (exponentialKernelLinearMap_norm_le hk ha hC hbound)

theorem exponentialKernelOperator_ae (f : L2Space ℝ) :
    exponentialKernelOperator hk ha hC hbound f =ᵐ[volume] kernelIntegral k f := by
  change (memLp_kernelIntegral hk ha hC hbound f).toLp (kernelIntegral k f) =ᵐ[volume] _
  exact MemLp.coeFn_toLp (memLp_kernelIntegral hk ha hC hbound f)

theorem exponentialKernelOperator_norm_le :
    ‖exponentialKernelOperator hk ha hC hbound‖ ≤ 2*C/a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact exponentialKernelLinearMap_norm_le hk ha hC hbound

#print axioms exponentialKernelLinearMap
#print axioms exponentialKernelOperator
#print axioms exponentialKernelOperator_norm_le

end Cantor.ThinSpectrum
