module

public import Cantor.InverseSpectral.InfiniteAbel.BoundedDirichletUniqueness
public import Mathlib.Topology.Piecewise

/-! # Actual bounded comparison on an unbounded part of a Denjoy domain

The positive part of a continuous subharmonic function is extended by
zero outside an open region. The literal frontier inequality proves
continuity and subharmonicity at its interface. A genuine logarithmic
barrier then proves the comparison without an assumption at infinity.
This will control harmonic-coordinate tails by the actual Martin function.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def positiveRegionExtension (u : ℂ → ℝ) (S : Set ℂ) : ℂ → ℝ := by
  classical
  exact S.piecewise (fun z => max (u z) 0) (fun _ => 0)

theorem positiveRegionExtension_nonneg (u : ℂ → ℝ) (S : Set ℂ) (z : ℂ) :
    0 ≤ positiveRegionExtension u S z := by
  classical
  by_cases hz : z ∈ S
  · simp only [positiveRegionExtension, Set.piecewise, if_pos hz]
    exact le_max_right _ _
  · simp only [positiveRegionExtension, Set.piecewise, if_neg hz, le_refl]

theorem continuous_positiveRegionExtension {u : ℂ → ℝ} {S : Set ℂ}
    (hc : Continuous u) (hfrontier : ∀ z ∈ frontier S, u z ≤ 0) :
    Continuous (positiveRegionExtension u S) := by
  classical
  rw [← continuousOn_univ]
  apply ContinuousOn.piecewise
  · intro z hz
    exact max_eq_right (hfrontier z hz.2)
  · exact (hc.max continuous_const).continuousOn
  · exact continuousOn_const

theorem subharmonicOn_positiveRegionExtension {u : ℂ → ℝ} {Ω S : Set ℂ}
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hc : Continuous u)
    (hu : SubharmonicOn u (Ω ∩ S))
    (hfrontier : ∀ z ∈ frontier S, u z ≤ 0) :
    SubharmonicOn (positiveRegionExtension u S) Ω := by
  classical
  have hv := continuous_positiveRegionExtension hc hfrontier
  refine ⟨hv.continuousOn, ?_⟩
  intro z hz
  by_cases hzS : z ∈ S
  · have hlocal : SubharmonicOn (fun z => max (u z) 0) (Ω ∩ S) :=
      hu.sup (harmonicOnNhd_const 0).subharmonicOn (hΩ.inter hS)
    have hglue : SubharmonicOn (positiveRegionExtension u S) (Ω ∩ S) :=
      hlocal.congr (hΩ.inter hS) (fun w hw => by
        simp only [positiveRegionExtension, Set.piecewise, if_pos hw.2])
    exact hglue.frequently_le_setAverage z ⟨hz, hzS⟩
  · apply (harmonicOnNhd_const 0).subharmonicOn.frequently_le_setAverage_of_le
      hΩ hv.continuousOn (fun w _ => positiveRegionExtension_nonneg u S w) hz
    simp only [positiveRegionExtension, Set.piecewise, if_neg hzS]

theorem bounded_subharmonic_nonpos_on_region {E A : Set ℝ}
    (hE : IsClosed E) (hA : MeasurableSet A) (hb : IsBounded A)
    (hm : 0 < volume.real A) (hsub : A ⊆ E) {u : ℂ → ℝ} {S : Set ℂ}
    (hS : IsOpen S) (hc : Continuous u)
    (hu : SubharmonicOn u ((realCarrier E)ᶜ ∩ S))
    (hfrontier : ∀ z ∈ frontier S, u z ≤ 0)
    (htrace : ∀ z ∈ realCarrier E, z ∈ S → u z ≤ 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z ∈ (realCarrier E)ᶜ, z ∈ S → u z ≤ B) :
    ∀ z ∈ S, u z ≤ 0 := by
  classical
  let v := positiveRegionExtension u S
  have hvc : Continuous v := continuous_positiveRegionExtension hc hfrontier
  have hvs : SubharmonicOn v (realCarrier E)ᶜ :=
    subharmonicOn_positiveRegionExtension (isClosed_realCarrier hE).isOpen_compl hS hc hu hfrontier
  have hvzero : ∀ z ∈ realCarrier E, v z = 0 := by
    intro z hz
    by_cases hzS : z ∈ S
    · simp only [v, positiveRegionExtension, Set.piecewise, if_pos hzS,
        max_eq_right (htrace z hz hzS)]
    · simp only [v, positiveRegionExtension, Set.piecewise, if_neg hzS]
  have hvbound : ∀ z ∈ (realCarrier E)ᶜ, v z ≤ B := by
    intro z hz
    by_cases hzS : z ∈ S
    · simp only [v, positiveRegionExtension, Set.piecewise, if_pos hzS]
      exact max_le (hbound z hz hzS) hB
    · simpa only [v, positiveRegionExtension, Set.piecewise, if_neg hzS] using hB
  have hle := bounded_subharmonic_nonpos_of_zero_denjoy_trace hE hA hb hm hsub hvs hB hvbound
    (fun ξ hξ => by
      simpa only [hvzero ξ hξ] using hvc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[(realCarrier E)ᶜ] ξ ≤ 𝓝 ξ))
  intro z hzS
  by_cases hz : z ∈ realCarrier E
  · exact htrace z hz hzS
  · have h := hle z hz
    simp only [v, positiveRegionExtension, Set.piecewise, if_pos hzS] at h
    exact (le_max_left (u z) 0).trans h

#print axioms positiveRegionExtension_nonneg
#print axioms continuous_positiveRegionExtension
#print axioms subharmonicOn_positiveRegionExtension
#print axioms bounded_subharmonic_nonpos_on_region

end Cantor.InverseSpectral.InfiniteAbel
