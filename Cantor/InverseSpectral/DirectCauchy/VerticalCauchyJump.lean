module

public import Cantor.InverseSpectral.DirectCauchy.MinimalHardyEndpoint
public import Cantor.InverseSpectral.DirectCauchy.VerticalTraceExtension
public import Cantor.InverseSpectral.DirectCauchy.MinimalReflectedHardy

/-! # Actual Cauchy jump identity from minimal hypotheses and vertical traces

These proofs adapt TwoSidedCauchy by AI agent /root/cover_asymptotics.
Only holomorphy off the carrier, the literal infinity normalization,
local radial integrability and actual vertical trace limits are used.
No stronger full-half-plane trace class is an implicit input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ComplexConjugate

theorem cauchy_of_two_sided_radial_and_vertical_traces
    {K : Set ℝ} {F : ℂ→ℂ} (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1)
    (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    (hupper : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞)
    (hlower : (∫⁻x in Icc (-1:ℝ) 2,
      radialMaximal (fun z => ‖conjugateReflection F z‖) x)<∞)
    {plus minus : ℝ→ℂ}
    (hp : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (plus x)))
    (hm : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)-(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (minus x)))
    {z : ℂ} (hz : 0<z.im) : F z=boundaryCauchyIntegral K plus minus z := by
  let p : ℝ→ℂ := fullBoundaryTrace K F plus
  let m : ℝ→ℂ := fullBoundaryTrace K F minus
  have htrace := full_line_upper_trace_of_vertical_carrier hK.isClosed hOmegaHol hp
  have hHardy := memHardy_one_of_compact_carrier_local_radial hK hK01 hOmegaHol hzero hupper
  have hpInt : Integrable p :=
    memLp_one_iff_integrable.mp (hHardy.memLp_of_ae_tendsto_slice htrace)
  obtain ⟨hmInt,hmzero⟩ := lower_trace_cauchy_eq_zero_of_vertical_carrier hK hK01 hOmegaHol hzero hlower hm
  have hmInt' : Integrable m := hmInt
  have hset : (∫t : ℝ,(p t-m t)/((t:ℂ)-z))=
      ∫t in K,(plus t-minus t)/((t:ℂ)-z) := by
    rw [←integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t∈K
    · rw [Set.indicator_of_mem ht]
      simp only [p,m,fullBoundaryTrace,if_pos ht]
    · rw [Set.indicator_of_notMem ht]
      simp only [p,m,fullBoundaryTrace,if_neg ht,sub_self,zero_div]
  have hdiff : (∫t : ℝ,(p t-m t)/((t:ℂ)-z))=(∫t : ℝ,p t/((t:ℂ)-z)) := by
    simp_rw [sub_div]
    rw [integral_sub (integrable_div_ofReal_sub hpInt hz.ne')
      (integrable_div_ofReal_sub hmInt' hz.ne'),hmzero z hz,sub_zero]
  have hrep := cauchy_of_compact_carrier_local_radial hK hK01 hOmegaHol hzero hupper htrace hz
  rw [←hdiff,hset] at hrep
  have hconstant : ((2*Real.pi:ℝ):ℂ)⁻¹*I⁻¹=(2*Real.pi*I)⁻¹ := by
    push_cast
    simp only [mul_inv_rev]
    ring
  unfold boundaryCauchyIntegral
  rw [hconstant]
  exact hrep

theorem eq_zero_of_equal_vertical_traces_and_two_sided_radial
    {K : Set ℝ} {F : ℂ→ℂ} (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1)
    (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    (hupper : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞)
    (hlower : (∫⁻x in Icc (-1:ℝ) 2,
      radialMaximal (fun z => ‖conjugateReflection F z‖) x)<∞)
    {plus minus : ℝ→ℂ}
    (hp : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (plus x)))
    (hm : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)-(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (minus x)))
    (heq : plus=ᵐ[volume.restrict K] minus) {z : ℂ} (hz : 0<z.im) : F z=0 := by
  rw [cauchy_of_two_sided_radial_and_vertical_traces hK hK01 hOmegaHol hzero hupper hlower hp hm hz]
  exact boundaryCauchyIntegral_eq_zero_of_trace_eq heq z

#print axioms cauchy_of_two_sided_radial_and_vertical_traces
#print axioms eq_zero_of_equal_vertical_traces_and_two_sided_radial

end Cantor.InverseSpectral.DirectCauchy
