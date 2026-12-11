module

public import Cantor.InverseSpectral.DirectCauchy.CarrierCauchyHolomorphy

/-! # The actual Cauchy jump formula on the whole carrier complement

The checked vertical-trace formula on the upper half-plane and actual
holomorphy of the carrier integral agree on an open neighborhood of i.
The canonical analytic identity theorem on the actual connected carrier
complement extends that formula to every gap and the lower half-plane.
Local radial integrability remains an explicit supporting premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem cauchy_off_carrier_of_two_sided_radial_and_vertical_traces
    {K : Set ℝ} {F : ℂ→ℂ} (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1)
    (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    (hupper : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞)
    (hlower : (∫⁻x in Icc (-1:ℝ) 2,
      radialMaximal (fun z => ‖conjugateReflection F z‖) x)<∞)
    {plus minus : ℝ→ℂ} (hpi : IntegrableOn plus K) (hmi : IntegrableOn minus K)
    (hp : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (plus x)))
    (hm : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)-(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (minus x))) :
    EqOn F (boundaryCauchyIntegral K plus minus) (realCarrier K)ᶜ := by
  have ho : IsOpen (realCarrier K)ᶜ := (isClosed_realCarrier hK.isClosed).isOpen_compl
  have hmK : (-1:ℝ)∉K := by
    intro ht
    have h := (hK01 ht).1
    norm_num at h
  have hpre := InfiniteAbel.isPreconnected_realCarrier_compl hmK
  have hI : I∈(realCarrier K)ᶜ := by
    intro h
    have h0 := h.1
    norm_num at h0
  apply (hOmegaHol.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_boundaryCauchyIntegral hK.isClosed hpi hmi).analyticOnNhd ho) hpre hI
  have hhalf : {z : ℂ|0<z.im}∈𝓝 I :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by norm_num)
  filter_upwards [hhalf] with z hz
  exact cauchy_of_two_sided_radial_and_vertical_traces hK hK01 hOmegaHol hzero hupper hlower hp hm hz

#print axioms cauchy_off_carrier_of_two_sided_radial_and_vertical_traces

end Cantor.InverseSpectral.DirectCauchy
