module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.LogMajorantIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual boundary dominated convergence across the logarithmic pole

The pole is a Lebesgue-null singleton, and the proved compact logarithmic
majorant is genuinely integrable. This proves convergence of the actual
Poisson-weighted slices, without assuming any boundary representation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology ENNReal

theorem tendsto_poisson_logarithmic_slices {u : ℂ→ℝ} {p C R : ℝ}
    (huc : ContinuousOn u ({(p : ℂ)} : Set ℂ)ᶜ) (hu0 : ∀z,0≤u z)
    (hC : 0≤C) (hR : 0≤R)
    (hbound : ∀x y : ℝ,x≠p → 0≤y →
      u ((x : ℂ)+(y : ℂ)*I)≤C+(Icc (-R) R).indicator (fun t=>|Real.log (|t-p|)|) x)
    {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    Tendsto (fun eps : ℝ=>∫x : ℝ,upperHalfPlanePoissonKernel z x*u ((x : ℂ)+(eps : ℂ)*I))
      (𝓝[>] 0) (𝓝 (∫x : ℝ,upperHalfPlanePoissonKernel z x*u (x : ℂ))) := by
  let B : ℝ→ℝ := fun x=>upperHalfPlanePoissonKernel z x*
    (C+(Icc (-R) R).indicator (fun t=>|Real.log (|t-p|)|) x)
  have hxpAE : ∀ᵐx : ℝ,x≠p := by rw [ae_iff];simp
  apply tendsto_integral_filter_of_dominated_convergence B
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    have hcont : Continuous (fun x : ℝ=>u ((x : ℂ)+(eps : ℂ)*I)) :=
      huc.comp_continuous (by fun_prop) (by
        intro x
        change (x : ℂ)+(eps : ℂ)*I∉{(p : ℂ)}
        intro heq
        have h := congrArg Complex.im (mem_singleton_iff.mp heq)
        simp only [add_im,ofReal_im,zero_add,mul_I_im,ofReal_re] at h
        have hpos : 0<eps := heps
        linarith)
    exact (measurable_upperHalfPlanePoissonKernel z).aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    filter_upwards [hxpAE] with x hxp
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (upperHalfPlanePoissonKernel_nonneg hz.le x),
      abs_of_nonneg (hu0 _)]
    exact mul_le_mul_of_nonneg_left (hbound x eps hxp (le_of_lt heps))
      (upperHalfPlanePoissonKernel_nonneg hz.le x)
  · exact integrable_poisson_logarithmic_majorant hz C p hR
  · filter_upwards [hxpAE] with x hxp
    have hxpC : (x : ℂ)∈({(p : ℂ)} : Set ℂ)ᶜ := by
      simpa only [mem_compl_iff,mem_singleton_iff,ofReal_inj] using hxp
    have hc : ContinuousAt u (x : ℂ) :=
      (huc _ hxpC).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hxpC)
    have hpath : Tendsto (fun eps : ℝ=>(x : ℂ)+(eps : ℂ)*I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have h := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const I).const_add (x : ℂ)
      simpa only [ofReal_zero,zero_mul,add_zero] using h.mono_left nhdsWithin_le_nhds
    exact (hc.tendsto.comp hpath).const_mul (upperHalfPlanePoissonKernel z x)

#print axioms tendsto_poisson_logarithmic_slices

end Cantor.InverseSpectral.InfiniteAbel
