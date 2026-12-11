module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicLift
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-! # Actual local subharmonicity across a zero Denjoy carrier

A continuous nonnegative function harmonic away from a closed carrier
and zero on that carrier is subharmonic across it. At a carrier point
the sub-mean inequality follows directly from nonnegativity. This is a
local supporting step toward boundary comparison, not boundary Harnack.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Set Complex Metric Filter MeasureTheory InnerProductSpace TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem subharmonicOn_of_nonneg_zero_closed_carrier {U K : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hK : IsClosed K) (huc : ContinuousOn u U)
    (hu : HarmonicOnNhd u (U \ K)) (hn : ∀z ∈ U, 0 ≤ u z)
    (hz : ∀z ∈ U ∩ K, u z = 0) : SubharmonicOn u U := by
  refine ⟨huc, ?_⟩
  intro z hzU
  by_cases hzK : z ∈ K
  · rw [hz z ⟨hzU, hzK⟩]
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hzU
    apply Filter.Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    have hsU : ball z s ⊆ U := (ball_subset_ball hs.2.le).trans hrU
    rw [setAverage_eq, smul_eq_mul]
    apply mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    exact integral_nonneg_of_ae
      (ae_restrict_of_forall_mem measurableSet_ball (fun w hw => hn w (hsU hw)))
  · exact hu.subharmonicOn.frequently_le_setAverage z ⟨hzU, hzK⟩

theorem denjoy_subharmonicOn {K : Set ℝ} (hK : IsClosed K) {U : Set ℂ}
    (hU : IsOpen U) {u : ℂ → ℝ} (huc : ContinuousOn u U)
    (hu : HarmonicOnNhd u (realCarrier K)ᶜ)
    (hn : ∀z ∈ U, 0 ≤ u z) (hz : ∀z ∈ U ∩ realCarrier K, u z = 0) :
    SubharmonicOn u U := by
  apply subharmonicOn_of_nonneg_zero_closed_carrier hU (isClosed_realCarrier hK) huc
    (hu.mono (fun _ hz => hz.2)) hn hz

#print axioms subharmonicOn_of_nonneg_zero_closed_carrier
#print axioms denjoy_subharmonicOn

end Cantor.InverseSpectral.DirectCauchy
