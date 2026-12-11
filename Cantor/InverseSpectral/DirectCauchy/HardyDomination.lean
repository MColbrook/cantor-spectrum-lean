module

public import Cantor.InverseSpectral.DirectCauchy.L1CauchyFormula
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.PoissonSlices

/-! # The genuine Hardy endpoint from actual integrable radial domination

Actual domination of all positive horizontal slices by one integrable
function proves H¹ membership. Dominated convergence of the true Poisson
integrals then proves the boundary representation at the endpoint p=1,
where the canonical weak-compactness theorem requires p>1. The checked
L¹ Cauchy theorem gives the literal Cauchy formula as a consequence.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open scoped Topology Real

theorem poisson_kernel_uniform_bound {z : ℂ} (hz : 0<z.im) (t : ℝ) :
    upperHalfPlanePoissonKernel z t≤1/(Real.pi*z.im) := by
  rw [upperHalfPlanePoissonKernel_eq]
  have hnorm : z.im^2≤Complex.normSq ((t:ℂ)-z) := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_sub,neg_sq]
    nlinarith [sq_nonneg (t-z.re)]
  calc
    _ ≤ z.im/(Real.pi*z.im^2) := div_le_div_of_nonneg_left hz.le
      (mul_pos Real.pi_pos (sq_pos_of_pos hz)) (mul_le_mul_of_nonneg_left hnorm Real.pi_pos.le)
    _ = _ := by field_simp

variable {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
  {g : ℝ→ℝ} (hg : Integrable g)
  (hbound : ∀ᵐx : ℝ,∀y : ℝ,0<y → ‖F ((x:ℂ)+(y:ℂ)*I)‖≤g x)

include hF hg hbound

theorem memHardy_one_of_integrable_domination : MemUpperHalfPlaneHardy 1 F := by
  have hg0 : ∀ᵐx : ℝ,0≤g x := hbound.mono (fun x hx =>
    (norm_nonneg _).trans (hx 1 (by norm_num)))
  apply MemUpperHalfPlaneHardy.of_eLpNorm_le hF (ENNReal.ofReal_lt_top)
  intro y hy
  have hc : Continuous (fun x : ℝ => F ((x:ℂ)+(y:ℂ)*I)) := by
    apply hF.continuousOn.comp_continuous (by fun_prop)
    intro x
    change 0<((x:ℂ)+(y:ℂ)*I).im
    simpa using hy
  rw [eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻x : ℝ,ENNReal.ofReal (g x) := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with x hx
      rw [←ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hx y hy)
    _ = ENNReal.ofReal (∫x : ℝ,g x) :=
      (ofReal_integral_eq_lintegral_ofReal hg hg0).symm

theorem eq_poisson_of_integrable_domination {f : ℝ→ℂ}
    (htrace : ∀ᵐx : ℝ,Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (f x)))
    {z : ℂ} (hz : 0<z.im) : F z=upperHalfPlanePoissonIntegralFun f z := by
  have hHardy := memHardy_one_of_integrable_domination hF hg hbound
  have hg0 : ∀ᵐx : ℝ,0≤g x := hbound.mono (fun x hx =>
    (norm_nonneg _).trans (hx 1 (by norm_num)))
  have hdom : Integrable (fun x : ℝ => upperHalfPlanePoissonKernel z x*g x) := by
    rw [show (fun x : ℝ => upperHalfPlanePoissonKernel z x*g x)=
      (fun x => g x*upperHalfPlanePoissonKernel z x) by funext x;ring]
    apply hg.mul_bdd (measurable_upperHalfPlanePoissonKernel z).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (upperHalfPlanePoissonKernel_nonneg hz.le x)]
    exact poisson_kernel_uniform_bound hz x
  have hlim : Tendsto (fun y : ℝ => upperHalfPlanePoissonIntegralFun
      (fun x : ℝ => F ((x:ℂ)+(y:ℂ)*I)) z) (𝓝[>] 0)
      (𝓝 (upperHalfPlanePoissonIntegralFun f z)) := by
    simp only [upperHalfPlanePoissonIntegralFun_def]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => upperHalfPlanePoissonKernel z x*g x)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((measurable_upperHalfPlanePoissonKernel z).aestronglyMeasurable.smul
        (hHardy.continuous_slice hy).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [hbound] with x hx
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (upperHalfPlanePoissonKernel_nonneg hz.le x)]
      exact mul_le_mul_of_nonneg_left (hx y hy) (upperHalfPlanePoissonKernel_nonneg hz.le x)
    · exact hdom
    · filter_upwards [htrace] with x hx
      exact hx.const_smul (upperHalfPlanePoissonKernel z x)
  have hshift : Tendsto (fun y : ℝ => F (z+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (F z)) := by
    have hc := (hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).continuousAt.tendsto
    have hy := (Complex.continuous_ofReal.tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    apply hc.comp
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using (hy.mul_const I).const_add z
  have heq : (fun y : ℝ => F (z+(y:ℂ)*I))=ᶠ[𝓝[>] 0]
      (fun y : ℝ => upperHalfPlanePoissonIntegralFun (fun x : ℝ => F ((x:ℂ)+(y:ℂ)*I)) z) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hHardy' : MemUpperHalfPlaneHardy (ENNReal.ofReal (1:ℝ)) F := by simpa using hHardy
    exact hHardy'.eq_upperHalfPlanePoissonIntegralFun_slice (by norm_num) hy hz
  exact tendsto_nhds_unique hshift (hlim.congr' heq.symm)

theorem cauchy_formula_of_integrable_domination {f : ℝ→ℂ}
    (htrace : ∀ᵐx : ℝ,Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (f x)))
    {z : ℂ} (hz : 0<z.im) :
    F z=(2*Real.pi*I)⁻¹*(∫t : ℝ,f t/((t:ℂ)-z)) := by
  have hHardy := memHardy_one_of_integrable_domination hF hg hbound
  have hf : Integrable f := memLp_one_iff_integrable.mp (hHardy.memLp_of_ae_tendsto_slice htrace)
  have hrep : ∀w∈upperHalfPlaneSet,F w=upperHalfPlanePoissonIntegralFun f w :=
    fun w hw => eq_poisson_of_integrable_domination hF hg hbound htrace (z:=w) hw
  have hP : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet :=
    hF.congr (fun w hw => (hrep w hw).symm)
  exact (hrep z hz).trans (L1_poisson_eq_cauchy_of_holomorphic hf hP hz)

#print axioms poisson_kernel_uniform_bound
#print axioms memHardy_one_of_integrable_domination
#print axioms eq_poisson_of_integrable_domination
#print axioms cauchy_formula_of_integrable_domination

end Cantor.InverseSpectral.DirectCauchy
