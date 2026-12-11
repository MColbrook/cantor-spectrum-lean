module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Bounded
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic

/-! # Actual vertical boundary densities of bounded harmonic functions

The representation is the canonical bounded harmonic Poisson theorem;
its density is identified by the canonical Fatou theorem. Both inputs
are proved theorems from the pinned Tau Ceti dependency.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti Filter InnerProductSpace
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology

theorem exists_poisson_density_vertical {u : ℂ→ℝ} {S : ℝ}
    (hu : HarmonicOnNhd u upperHalfPlaneSet) (hS : ∀z∈upperHalfPlaneSet,|u z|≤S) :
    ∃w : ℝ→ℝ,Measurable w ∧ (∀x,|w x|≤S) ∧
      (∀z∈upperHalfPlaneSet,u z=∫x,upperHalfPlanePoissonKernel z x*w x) ∧
      ∀ᵐx:ℝ,Tendsto (fun t:ℝ=>u ((x:ℂ)+t*I)) (𝓝[>]0) (𝓝 (w x)) := by
  obtain ⟨w,hwmeas,hwb,hrep⟩:=exists_eq_integral_upperHalfPlanePoissonKernel_mul_of_abs_le hu hS
  have hwi : Integrable (fun x=>(w x:ℂ)) upperHalfPlanePoissonMeasure := by
    apply Integrable.of_bound (Complex.continuous_ofReal.measurable.comp hwmeas).aestronglyMeasurable S
    exact Filter.Eventually.of_forall (fun x=>by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hwb x)
  have hre (z : ℂ) : (upperHalfPlanePoissonIntegralFun (fun x=>(w x:ℂ)) z).re=
      ∫x,upperHalfPlanePoissonKernel z x*w x := by
    simpa only [Complex.ofReal_re] using re_upperHalfPlanePoissonIntegralFun hwi z
  refine ⟨w,hwmeas,hwb,hrep,?_⟩
  filter_upwards [ae_tendsto_vertical_upperHalfPlanePoissonIntegralFun hwi] with x hx
  have hh:=Complex.continuous_re.tendsto (w x:ℂ) |>.comp hx
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  change (upperHalfPlanePoissonIntegralFun (fun x=>(w x:ℂ)) ((x:ℂ)+t*I)).re=u ((x:ℂ)+t*I)
  rw [hre]
  exact (hrep ((x:ℂ)+t*I) (by simpa using ht)).symm

#print axioms exists_poisson_density_vertical

end Cantor.InverseSpectral.HomogeneousPW
