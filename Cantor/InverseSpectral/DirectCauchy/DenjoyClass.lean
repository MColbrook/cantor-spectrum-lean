module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMajorantTransfer
public import Cantor.InverseSpectral.DirectCauchy.L1CauchyKernel

/-! # A stronger full-half-plane-trace Denjoy Hardy differential interface

The holomorphy, infinity normalization and power-majorant conditions
follow the analytic setting of Zinsmeister (1989), Corollary 1(6).
The trace fields below are STRONGER: they require limits through the
entire upper and lower half-planes. The source requires nontangential
traces. Thus this is an internal subclass, not the literal full source
class. The separate NontangentialClass module records the source's
cone-filter interface. No Cauchy identity, injectivity, or inverse-
existence theorem is a structure field. Full-trace membership must be
proved explicitly whenever this stronger interface is used.

The definitions below are interfaces, not a proof of the direct Cauchy
theorem or of membership of a divisor-product differential.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Set InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def HasPowerHarmonicMajorant (K : Set ℝ) (F : ℂ→ℂ) : Prop :=
  ∃alpha : ℝ,0<alpha ∧ ∃u : ℂ→ℝ,
    HarmonicOnNhd u (realCarrier K)ᶜ ∧
    (∀z∈(realCarrier K)ᶜ,0≤u z) ∧
    ∀z∈(realCarrier K)ᶜ,‖F z‖^alpha≤u z

structure DenjoyHardyDifferential (K : Set ℝ) (F : ℂ→ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F (realCarrier K)ᶜ
  zeroAtInfinity : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0)
  powerMajorant : HasPowerHarmonicMajorant K F
  integrableTraces : ∃plus minus : ℝ→ℂ,
    IntegrableOn plus K ∧ IntegrableOn minus K ∧
    (∀ᵐ(x : ℝ) ∂volume.restrict K,Tendsto F (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x:ℂ)) (𝓝 (plus x))) ∧
    (∀ᵐ(x : ℝ) ∂volume.restrict K,Tendsto F (𝓝[{z : ℂ|z.im<0}] (x:ℂ)) (𝓝 (minus x)))

def boundaryCauchyIntegral (K : Set ℝ) (plus minus : ℝ→ℂ) (z : ℂ) : ℂ :=
  ((2*Real.pi:ℝ):ℂ)⁻¹*I⁻¹*(∫t in K,(plus t-minus t)/((t:ℂ)-z))

theorem boundaryCauchyIntegral_eq_zero_of_trace_eq {K : Set ℝ} {plus minus : ℝ→ℂ}
    (htrace : plus=ᵐ[volume.restrict K] minus) (z : ℂ) :
    boundaryCauchyIntegral K plus minus z=0 := by
  unfold boundaryCauchyIntegral
  have heq : (fun t : ℝ => (plus t-minus t)/((t:ℂ)-z))=ᵐ[volume.restrict K] 0 := by
    filter_upwards [htrace] with t ht
    simp only [ht,sub_self,zero_div,Pi.zero_apply]
  rw [integral_congr_ae heq]
  simp

theorem boundaryCauchyIntegral_congr_traces {K : Set ℝ} {plus minus plus' minus' : ℝ→ℂ}
    (hp : plus=ᵐ[volume.restrict K] plus') (hm : minus=ᵐ[volume.restrict K] minus') (z : ℂ) :
    boundaryCauchyIntegral K plus minus z=boundaryCauchyIntegral K plus' minus' z := by
  unfold boundaryCauchyIntegral
  have hint : (∫t in K,(plus t-minus t)/((t:ℂ)-z))=
      ∫t in K,(plus' t-minus' t)/((t:ℂ)-z) := by
    apply integral_congr_ae
    filter_upwards [hp,hm] with t ht ht'
    rw [ht,ht']
  rw [hint]

#print axioms boundaryCauchyIntegral_eq_zero_of_trace_eq
#print axioms boundaryCauchyIntegral_congr_traces

end Cantor.InverseSpectral.DirectCauchy
