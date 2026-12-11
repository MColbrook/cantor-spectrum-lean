/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors; generalized by Codex (AI).
-/
module

public import Cantor.InverseSpectral.PrimitiveInfinity
public import TauCeti.Analysis.InnerProductSpace.SegmentDistIntegral
public import TauCeti.Topology.ClusterSet

/-! # Boundary limits of primitives with integrable power singularities

The actual derivative estimate gives a quantitative Holder bound, hence a
genuine boundary limit by completeness. This generalizes the canonical
TauCeti SchwarzChristoffel/Vertex.lean proof at revision
2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0; no primitive limit is assumed.
Reproduce with `python3 scripts/generalize_primitive_boundary.py`.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral

open Bornology Complex Filter MeasureTheory Set Topology UpperHalfPlane TauCeti

variable {F f : ℂ→ℂ}

theorem dist_primitive_le_power (hder : ∀z∈upperHalfPlaneSet, HasDerivAt F (f z) z)
    {p : ℂ} {C u ρ : ℝ} (hu : -1 < u) (hu0 : u ≤ 0) (hC : 0 ≤ C) (hp : p.im ≤ 0)
    (hbd : ∀ y ∈ Metric.ball p ρ ∩ upperHalfPlaneSet,
      ‖f y‖ ≤ C * dist y p ^ u)
    {z w : ℂ} (hz : z ∈ Metric.ball p ρ ∩ upperHalfPlaneSet)
    (hw : w ∈ Metric.ball p ρ ∩ upperHalfPlaneSet) :
    dist (F z) (F w)
      ≤ C * (2 / (u + 1)) * ‖z - w‖ ^ (u + 1) := by
  have hconv : Convex ℝ (Metric.ball p ρ ∩ upperHalfPlaneSet) :=
    (convex_ball p ρ).inter (convex_halfSpace_im_gt 0)
  have hγcont : Continuous fun s : ℝ => w + (s : ℂ) * (z - w) := by fun_prop
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1,
      w + (s : ℂ) * (z - w) ∈ Metric.ball p ρ ∩ upperHalfPlaneSet := by
    intro s hs
    have hmix := hconv hw hz (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1 (by ring)
    have heq : (1 - s) • w + s • z = w + (s : ℂ) * (z - w) := by
      simp only [Complex.real_smul]
      push_cast
      ring
    rwa [heq] at hmix
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, w + (s : ℂ) * (z - w) ≠ p := by
    intro s hs hcon
    have him := (hmem s hs).2
    rw [hcon] at him
    exact absurd him (not_lt.mpr hp)
  -- the speed along the segment, bounded by the integrable dominating function
  have hB : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖z - w‖ * ‖f (w + (s : ℂ) * (z - w))‖
        ≤ ‖z - w‖ * (C * dist (w + (s : ℂ) * (z - w)) p ^ u) :=
    fun s hs => mul_le_mul_of_nonneg_left (hbd _ (hmem s hs)) (norm_nonneg _)
  have hBi : IntervalIntegrable
      (fun s : ℝ => ‖z - w‖ * (C * dist (w + (s : ℂ) * (z - w)) p ^ u)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (continuousOn_const.mul
      ((hγcont.dist continuous_const).continuousOn.rpow_const fun s hs =>
        Or.inl fun h => hne s hs (by rwa [dist_eq_zero] at h)))
  have hkey := norm_primitive_sub_le_integral hder zero_le_one
    (fun s hs => (hmem s hs).2) hB hBi
  have h1 : w + ((1 : ℝ) : ℂ) * (z - w) = z := by push_cast; ring
  have h0 : w + ((0 : ℝ) : ℂ) * (z - w) = w := by push_cast; ring
  simp only [h1, h0] at hkey
  rw [dist_eq_norm]
  refine hkey.trans ?_
  calc (∫ s in (0 : ℝ)..1, ‖z - w‖ * (C * dist (w + (s : ℂ) * (z - w)) p ^ u))
      = C * ((∫ s in (0 : ℝ)..1, dist (w + (s : ℂ) * (z - w)) p ^ u) * ‖z - w‖) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
    _ ≤ C * (2 / (u + 1) * ‖z - w‖ ^ (u + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        simpa only [Complex.real_smul] using
          TauCeti.integral_dist_rpow_segment_le (p := p) (z := z) (w := w) hu hu0
    _ = C * (2 / (u + 1)) * ‖z - w‖ ^ (u + 1) := by ring

theorem exists_tendsto_primitive_boundary_of_power_bound
    (hder : ∀z∈upperHalfPlaneSet, HasDerivAt F (f z) z)
    {p : ℂ} {C u ρ₀ : ℝ} (hu : -1<u) (hu0 : u≤0) (hC : 0<C)
    (hp : p.im≤0) (hρ₀ : 0<ρ₀)
    (hbd : ∀z∈Metric.ball p ρ₀∩upperHalfPlaneSet, ‖f z‖≤C*dist z p ^ u) :
    ∃v : ℂ, Tendsto F (𝓝[upperHalfPlaneSet] p) (𝓝 v) := by
  have hu1 : 0<u+1 := by linarith
  refine exists_tendsto_of_forall_exists fun ε hε => ?_
  -- `C * (2 / (u + 1)) * (2 * ρ) ^ (u + 1) → 0` as `ρ → 0⁺`, so some radius `ρ ≤ ρ₀` makes it
  -- less than `ε`.
  have hK : 0 < C * (2 / (u + 1)) := by positivity
  have hlim : Tendsto (fun ρ : ℝ => C * (2 / (u + 1)) * (2 * ρ) ^ (u + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ρ : ℝ => C * (2 / (u + 1)) * (2 * ρ) ^ (u + 1) :=
      continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ => .inr hu1.le)
    simpa [Real.zero_rpow hu1.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ρ, hρε, hρpos, hρle⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (Ioc_mem_nhdsGT hρ₀)).exists
  refine ⟨ρ, hρpos, fun z hz w hw => ?_⟩
  have hzw : ‖z - w‖ ≤ 2 * ρ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right z w p, Metric.mem_ball.mp hz.2, Metric.mem_ball.mp hw.2]
  have hρball : Metric.ball p ρ ⊆ Metric.ball p ρ₀ := Metric.ball_subset_ball hρle
  calc dist (F z) (F w)
      ≤ C * (2 / (u + 1)) * ‖z - w‖ ^ (u + 1) :=
        dist_primitive_le_power hder hu hu0 hC.le hp hbd
          ⟨hρball hz.2, hz.1⟩ ⟨hρball hw.2, hw.1⟩
    _ ≤ C * (2 / (u + 1)) * (2 * ρ) ^ (u + 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hzw hu1.le) hK.le
    _ ≤ ε := hρε.le


#print axioms dist_primitive_le_power
#print axioms exists_tendsto_primitive_boundary_of_power_bound

end Cantor.InverseSpectral
