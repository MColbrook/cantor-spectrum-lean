module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.BoundaryTrace
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # The actual measure resolvent transform with an L1 intersection Lp density

The equality is valid at every complex parameter by the literal density
integration formula. The trace theorem carries the actual measure
transform, rather than a separately postulated analytic function.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped FourierTransform Real ENNReal Convolution Topology

theorem resolventTransform_eq_densityCauchyIntegral {nu : Measure ℝ} {w : ℝ → ℝ}
    (hw : Integrable w volume) (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu) (z : ℂ) :
    resolventTransform nu z=densityCauchyIntegral w z := by
  rw [resolventTransform_apply,←hrepr,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hw.aestronglyMeasurable.aemeasurable hw0]
  unfold densityCauchyIntegral
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.resolvent_real_eq_inv,Complex.real_smul,div_eq_mul_inv]

theorem exists_resolventTransform_boundary_trace_of_density {nu : Measure ℝ} {w : ℝ → ℝ}
    (hw : Integrable w volume) (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu)
    {p : ℝ≥0∞} (hp : 1<p) (hpt : p≠∞) (hwp : MemLp w p volume) :
    ∃f : Lp ℂ p (volume:Measure ℝ),
      (∀ᵐ x : ℝ,∀α : ℝ,Tendsto (resolventTransform nu)
        (nontangentialFilter α x) (𝓝 (f x))) ∧
      (∀ᵐ x : ℝ,Tendsto (fun y : ℝ => resolventTransform nu ((x:ℂ)+y*I))
        (𝓝[>] 0) (𝓝 (f x))) ∧
      Tendsto (fun y : ℝ => eLpNorm
        (fun x : ℝ => resolventTransform nu ((x:ℂ)+y*I)-f x) p volume)
        (𝓝[>] 0) (𝓝 0) := by
  have heq : resolventTransform nu=densityCauchyIntegral w :=
    funext (resolventTransform_eq_densityCauchyIntegral hw hw0 hrepr)
  rw [heq]
  exact exists_densityCauchyIntegral_boundary_trace hw hp hpt hwp.ofReal

#print axioms resolventTransform_eq_densityCauchyIntegral
#print axioms exists_resolventTransform_boundary_trace_of_density

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
