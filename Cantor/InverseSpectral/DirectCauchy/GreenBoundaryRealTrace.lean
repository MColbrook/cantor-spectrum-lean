module

public import Cantor.InverseSpectral.DirectCauchy.SliceBoundaryDerivative
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenCauchy

/-! # The real part of an actual Green boundary trace

The genuine Green differential is minus the real horizontal derivative.
Its actual slice-integral convergence and the continuous zero Green
boundary therefore force the real part of the limiting trace to vanish
almost everywhere on the carrier. Slice convergence and local trace
integrability are explicit supporting premises here; the Hardy theorem
must supply them in the final original-only application.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem hasDerivAt_real_horizontal_slice {g : ℂ→ℝ} {x eta : ℝ}
    (hg : DifferentiableAt ℝ g ((x:ℂ)+(eta:ℂ)*I)) :
    HasDerivAt (fun t : ℝ => g ((t:ℂ)+(eta:ℂ)*I))
      (-(complexGreenDifferential g ((x:ℂ)+(eta:ℂ)*I)).re) x := by
  have hline : HasDerivAt (fun t : ℝ => (t:ℂ)+(eta:ℂ)*I) (1:ℂ) x :=
    Complex.ofRealCLM.hasDerivAt.add_const _
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt x hline
  have hreal := re_complexGreenDifferential_mul hg (1:ℂ)
  rw [mul_one] at hreal
  have heq : fderiv ℝ g ((x:ℂ)+(eta:ℂ)*I) 1=
      -(complexGreenDifferential g ((x:ℂ)+(eta:ℂ)*I)).re := by linarith
  simpa only [Function.comp_def,heq] using! hcomp

theorem green_real_trace_zero_on_carrier {K : Set ℝ} (hK : MeasurableSet K)
    {g : ℂ→ℝ} (hgc : Continuous g) (hgh : HarmonicOnNhd g upperHalfPlaneSet)
    (hgzero : ∀x∈K,g (x:ℂ)=0) {f : ℝ→ℂ}
    (hf : LocallyIntegrable (fun x : ℝ => -(f x).re) volume)
    (hconv : ∀a b : ℝ,Tendsto
      (fun eta : ℝ => ∫x in a..b,-(complexGreenDifferential g ((x:ℂ)+(eta:ℂ)*I)).re)
      (𝓝[>] 0) (𝓝 (∫x in a..b,-(f x).re))) :
    ∀ᵐ(x : ℝ) ∂volume.restrict K,(f x).re=0 := by
  have hH : IsOpen upperHalfPlaneSet := by
    change IsOpen {z : ℂ|(0:ℝ)<z.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hgrad := (analyticOnNhd_complexGreenDifferential hH hgh).continuousOn
  have htrace (x : ℝ) : Tendsto (fun eta : ℝ => g ((x:ℂ)+(eta:ℂ)*I))
      (𝓝[>] 0) (𝓝 (g (x:ℂ))) := by
    have ht : Continuous (fun eta : ℝ => g ((x:ℂ)+(eta:ℂ)*I)) := hgc.comp (by fun_prop)
    simpa only [ofReal_zero,zero_mul,add_zero] using!
      (ht.tendsto 0).mono_left nhdsWithin_le_nhds
  have hderiv (eta : ℝ) (heta : 0<eta) (x : ℝ) :=
    hasDerivAt_real_horizontal_slice
      ((hgh _ (by change 0<((x:ℂ)+(eta:ℂ)*I).im;simpa using heta)).1.differentiableAt two_ne_zero)
  have hcont (eta : ℝ) (heta : 0<eta) :
      Continuous (fun x : ℝ => -(complexGreenDifferential g ((x:ℂ)+(eta:ℂ)*I)).re) := by
    have hc : Continuous (fun x : ℝ => complexGreenDifferential g ((x:ℂ)+(eta:ℂ)*I)) :=
      hgrad.comp_continuous (by fun_prop) (by intro x;change 0<((x:ℂ)+(eta:ℂ)*I).im;simpa using heta)
    exact (Complex.continuous_re.comp hc).neg
  have hz := boundary_slice_derivative_zero_on_carrier hK htrace hderiv hcont hf hconv hgzero
  filter_upwards [hz] with x hx
  exact neg_eq_zero.mp hx

#print axioms hasDerivAt_real_horizontal_slice
#print axioms green_real_trace_zero_on_carrier

end Cantor.InverseSpectral.DirectCauchy
