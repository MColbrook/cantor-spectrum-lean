module

public import Cantor.InverseSpectral.InfiniteAbel.LocalScaleBoundaryDecay

/-! # Actual positive-part subharmonicity through a closed real carrier

At carrier points the positive part is zero and its global
nonnegativity proves the sub-mean inequality. Away from the carrier it
is the maximum of a genuine harmonic function and zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem subharmonicOn_positivePart_through_carrier {K : Set ℝ} (hK : IsClosed K)
    {u : ℂ → ℝ} (hc : Continuous u) {c : ℝ} {a : ℂ} {R : ℝ}
    (hu : HarmonicOnNhd u (ball a R \ realCarrier K))
    (htrace : ∀ z ∈ realCarrier K, z ∈ ball a R → u z ≤ c) :
    SubharmonicOn (fun z => max (u z-c) 0) (ball a R) := by
  have ho : IsOpen (ball a R \ realCarrier K) := isOpen_ball.sdiff (isClosed_realCarrier hK)
  have hnonneg : ∀ z : ℂ, 0 ≤ max (u z-c) 0 := fun _ => le_max_right _ _
  have hlocal : SubharmonicOn (fun z => max (u z-c) 0) (ball a R \ realCarrier K) :=
    (hu.sub (harmonicOnNhd_const c)).subharmonicOn.sup (harmonicOnNhd_const 0).subharmonicOn ho
  refine ⟨((hc.sub continuous_const).max continuous_const).continuousOn, fun z hz => ?_⟩
  by_cases hzK : z ∈ realCarrier K
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro r
    rw [max_eq_right (sub_nonpos.mpr (htrace z hzK hz))]
    exact average_nonneg hnonneg
  · exact hlocal.frequently_le_setAverage z ⟨hz, hzK⟩

#print axioms subharmonicOn_positivePart_through_carrier

end Cantor.InverseSpectral.InfiniteAbel
