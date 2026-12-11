module

public import Cantor.InverseSpectral.InfiniteAbel.CenteredCompactBarriers

/-! # Actual positive harmonic zero-carrier potentials give genuine barriers

This structural lemma constructs actual weak barriers from continuity,
harmonicity, strict interior positivity and zero carrier values. The
proved Bouligand argument supplies strong barriers on every disk.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set Filter TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem isWeakBarrier_of_positive_harmonic_zero_carrier
    {K : Set ℝ} {g : ℂ → ℝ} (hc : Continuous g)
    (hh : HarmonicOnNhd g (realCarrier K)ᶜ)
    (hpos : ∀z ∈ (realCarrier K)ᶜ, 0 < g z)
    (hzero : ∀z ∈ realCarrier K, g z=0)
    {ξ : ℂ} (hξ : ξ ∈ realCarrier K) : IsWeakBarrier (realCarrier K)ᶜ ξ g := by
  refine ⟨⟨1,one_pos,(hh.neg.mono inter_subset_left).subharmonicOn,
    fun z hz => hpos z hz.1⟩,?_⟩
  simpa only [hzero ξ hξ] using
    (hc.continuousAt.tendsto.mono_left (show 𝓝[(realCarrier K)ᶜ] ξ ≤ 𝓝 ξ from nhdsWithin_le_nhds))

theorem ball_carrier_barriers_of_positive_harmonic {K : Set ℝ} (hK : IsClosed K)
    {g : ℂ → ℝ} (hc : Continuous g) (hh : HarmonicOnNhd g (realCarrier K)ᶜ)
    (hpos : ∀z ∈ (realCarrier K)ᶜ, 0 < g z) (hzero : ∀z ∈ realCarrier K, g z=0)
    (c : ℂ) (R : ℝ) :
    ∀ξ ∈ frontier (ball c R \ realCarrier K), ∃w : ℂ → ℝ, IsBarrier (ball c R \ realCarrier K) ξ w :=
  InfiniteAbel.ball_sdiff_barriers_of_weak_carrier (isClosed_realCarrier hK)
    (fun ξ hξ => ⟨g,isWeakBarrier_of_positive_harmonic_zero_carrier hc hh hpos hzero hξ⟩) c R

#print axioms isWeakBarrier_of_positive_harmonic_zero_carrier
#print axioms ball_carrier_barriers_of_positive_harmonic

end Cantor.InverseSpectral.DirectCauchy
