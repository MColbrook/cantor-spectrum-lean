module

public import Cantor.InverseSpectral.InfiniteAbel.LocalBoundaryDecay
public import Mathlib.Topology.TietzeExtension

/-! # Genuine homogeneous boundary decay with only local closed-ball continuity

Canonical Tietze constructs an actual continuous extension of the given
closed-ball values. The proved local logarithmic contraction applies to
that extension and returns to the original values inside the ball. This
allows genuine Green kernels with a separate pole outside the local ball.
No global continuity across that pole is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem local_closed_homogeneous_boundary_decay {E : Set ℝ} (hE : IsClosed E)
    {c R kappa M : ℝ} (hR : 0 < R) (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ r : ℝ, 0 < r → ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (c-r) (c+r)))
    {u : ℂ → ℝ} (hu : SubharmonicOn u (ball (c : ℂ) R))
    (hc : ContinuousOn u (closedBall (c : ℂ) R))
    (hzero : ∀ ξ ∈ realCarrier E, ‖ξ-(c : ℂ)‖ ≤ R → u ξ = 0) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖z-(c : ℂ)‖ ≤ R → u z ≤ M) :
    ∀ n : ℕ, ∀ z : ℂ, ‖z-(c : ℂ)‖ ≤ R/(8 : ℝ)^n →
      u z ≤ M*(1-Real.log 2/densityBarrierDenominator kappa)^n := by
  let K := closedBall (c : ℂ) R
  let f : C(K, ℝ) := ⟨fun z => u z, continuousOn_iff_continuous_restrict.mp hc⟩
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq (isClosed_closedBall : IsClosed K) f
  have hmatch : ∀ z ∈ K, v z = u z := by
    intro z hz
    exact congrArg (fun g : C(K, ℝ) => g ⟨z, hz⟩) hv
  have hvs : SubharmonicOn v (ball (c : ℂ) R) := hu.congr isOpen_ball
    (fun z hz => hmatch z (ball_subset_closedBall hz))
  have hdecay := local_homogeneous_boundary_geometric_decay hE hR hk hk1 hden hvs v.continuous
    (fun ξ hξ hdist => (hmatch ξ (by simpa only [K, mem_closedBall, dist_eq_norm] using hdist)).trans
      (hzero ξ hξ hdist)) hM
    (fun z hz => (hmatch z (by simpa only [K, mem_closedBall, dist_eq_norm] using hz)).trans_le
      (hbound z hz))
  intro n z hz
  have hzR : ‖z-(c : ℂ)‖ ≤ R := hz.trans (div_le_self hR.le
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)))
  rw [← hmatch z (by simpa only [K, mem_closedBall, dist_eq_norm] using hzR)]
  exact hdecay n z hz

#print axioms local_closed_homogeneous_boundary_decay

end Cantor.InverseSpectral.InfiniteAbel
