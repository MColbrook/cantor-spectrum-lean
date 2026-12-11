module

public import Cantor.InverseSpectral.HomogeneousPW.PoissonLower
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Value
public import TauCeti.Analysis.Complex.Basic

/-! # The genuine continuous even Poisson extension of bounded nonnegative data

The function in the upper half-plane is the canonical Poisson integral
of the literal density measure. Its actual continuous boundary values
are proved, then reflected continuously across the real axis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology ENNReal NNReal

def densityPoisson (f : ℝ→ℝ≥0) : ℂ→ℝ :=
  upperHalfPlanePoissonIntegral (volume.withDensity fun x=>(f x:ℝ≥0∞))

theorem densityPoisson_eq_integral {f : ℝ→ℝ≥0} (hf : Continuous f) (z : ℂ) :
    densityPoisson f z=∫x,upperHalfPlanePoissonKernel z x*(f x:ℝ) := by
  rw [densityPoisson,upperHalfPlanePoissonIntegral_def,
    integral_withDensity_eq_integral_smul₀ hf.measurable.aemeasurable]
  congr 1
  funext x
  rw [NNReal.smul_def,smul_eq_mul]
  ring

def closedDensityPoisson (f : ℝ→ℝ≥0) (z : ℂ) : ℝ :=
  if 0<z.im then densityPoisson f z else (f z.re:ℝ)

theorem continuousOn_closedDensityPoisson {f : ℝ→ℝ≥0} (hf : Continuous f)
    (hf1 : ∀x,(f x:ℝ)≤1) : ContinuousOn (closedDensityPoisson f) {z : ℂ | 0≤z.im} := by
  have hfr : Continuous (fun x=>(f x:ℝ)) := continuous_subtype_val.comp hf
  intro z hz
  by_cases hp : 0<z.im
  · have heq : closedDensityPoisson f=ᶠ[𝓝 z] densityPoisson f := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hp] with w hw
      exact if_pos hw
    have hh := harmonicOnNhd_upperHalfPlanePoissonIntegral
      (volume.withDensity fun x=>(f x:ℝ≥0∞)) z hp
    exact ((continuousAt_congr heq).mpr hh.1.continuousAt).continuousWithinAt
  · have him : z.im=0 := le_antisymm (le_of_not_gt hp) hz
    have hzreal : (z.re:ℂ)=z := by simpa only [him,ofReal_zero,zero_mul,add_zero] using re_add_im z
    have hlim : Tendsto (densityPoisson f) (𝓝[UpperHalfPlane.upperHalfPlaneSet] z)
        (𝓝 (f z.re:ℝ)) := by
      rw [←hzreal]
      simpa only [←densityPoisson_eq_integral hf,ofReal_re,UpperHalfPlane.upperHalfPlaneSet] using!
        tendsto_integral_upperHalfPlanePoissonKernel_mul hfr.aestronglyMeasurable
          (fun x=>by simpa only [abs_of_nonneg (f x).coe_nonneg] using hf1 x)
          (hfr.continuousAt (x:=z.re))
    have hset : {z : ℂ | 0≤z.im}=UpperHalfPlane.upperHalfPlaneSet∪{z : ℂ | z.im=0} := by
      ext w
      change 0≤w.im ↔ 0<w.im ∨ w.im=0
      constructor
      · intro h
        rcases h.eq_or_lt with h|h
        · exact Or.inr h.symm
        · exact Or.inl h
      · rintro (h|h)
        · exact h.le
        · simp only [h,le_refl]
    change Tendsto (closedDensityPoisson f) (𝓝[{z : ℂ | 0≤z.im}] z)
      (𝓝 (closedDensityPoisson f z))
    rw [show closedDensityPoisson f z=(f z.re:ℝ) by simp [closedDensityPoisson,hp],hset,
      nhdsWithin_union]
    apply Tendsto.sup
    · apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (if_pos hw).symm
    · apply ((hfr.comp Complex.continuous_re).tendsto z).mono_left nhdsWithin_le_nhds |>.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      change (f w.re:ℝ)=closedDensityPoisson f w
      rw [closedDensityPoisson,if_neg (not_lt_of_ge (by simpa only [hw] using (le_refl (0:ℝ))))]

def foldUpper (z : ℂ) : ℂ := (z.re:ℂ)+((|z.im|:ℝ):ℂ)*I

theorem continuous_foldUpper : Continuous foldUpper := by unfold foldUpper; fun_prop

theorem foldUpper_im_nonneg (z : ℂ) : 0≤(foldUpper z).im := by
  simpa only [foldUpper,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using abs_nonneg z.im

theorem foldUpper_eq_self {z : ℂ} (hz : 0≤z.im) : foldUpper z=z := by
  simp only [foldUpper,abs_of_nonneg hz,re_add_im]

def evenDensityPoisson (f : ℝ→ℝ≥0) : ℂ→ℝ := closedDensityPoisson f∘foldUpper

theorem continuous_evenDensityPoisson {f : ℝ→ℝ≥0} (hf : Continuous f)
    (hf1 : ∀x,(f x:ℝ)≤1) : Continuous (evenDensityPoisson f) :=
  (continuousOn_closedDensityPoisson hf hf1).comp_continuous continuous_foldUpper foldUpper_im_nonneg

theorem evenDensityPoisson_upper {f : ℝ→ℝ≥0} {z : ℂ} (hz : 0<z.im) :
    evenDensityPoisson f z=densityPoisson f z := by
  rw [evenDensityPoisson,Function.comp_apply,foldUpper_eq_self hz.le,closedDensityPoisson,if_pos hz]

theorem evenDensityPoisson_real (f : ℝ→ℝ≥0) (x : ℝ) : evenDensityPoisson f (x:ℂ)=(f x:ℝ) := by
  simp [evenDensityPoisson,foldUpper,closedDensityPoisson]

#print axioms densityPoisson_eq_integral
#print axioms continuousOn_closedDensityPoisson
#print axioms continuous_evenDensityPoisson
#print axioms evenDensityPoisson_upper

end Cantor.InverseSpectral.HomogeneousPW
