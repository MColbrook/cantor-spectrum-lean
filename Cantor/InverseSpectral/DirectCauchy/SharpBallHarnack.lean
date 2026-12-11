module

public import Cantor.InverseSpectral.DirectCauchy.SubharmonicMean
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-! # Actual sharp planar Harnack comparison

The canonical proved Poisson-kernel comparison is integrated against
the actual nonnegative boundary values. The actual Dirichlet Poisson
representation identifies both integrals with the harmonic function.
The planar theorem is transported by the genuine linear isometry.
Reuse: Tau Ceti contributors, Apache-2.0, GreenFunction/Ball.lean and
PoissonIntegral/Ball.lean at the pinned canonical revision.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open InnerProductSpace MeasureTheory Metric Set TauCeti Complex
open scoped Topology

theorem sharp_harnack_unit_ball {n : ℕ} (hn : n ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (huc : ContinuousOn u (closedBall 0 1))
    (hpos : ∀z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ u z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    u x ≤ ((1 + ‖x‖) / (1 - ‖x‖)^(n-1)) * u 0 := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y => u y
  have hg : Continuous g := huc.comp_continuous continuous_subtypeVal
    (fun y => sphere_subset_closedBall y.property)
  have hgi : Integrable g volume.toSphere := by
    simpa only [integrableOn_univ] using hg.continuousOn.integrableOn_compact isCompact_univ
  have hrep := eqOn_ballPoissonIntegral_of_harmonicOnNhd hn huc hu
  rw [hrep (mem_ball_zero_iff.mpr hx), hrep (mem_ball_self (by norm_num)),
    ballPoissonIntegral_def, ballPoissonIntegral_def, ←integral_const_mul]
  apply integral_mono (integrable_ballPoissonKernel_mul hgi)
    ((integrable_ballPoissonKernel_mul hgi).const_mul _)
  intro y
  have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  have hk := ballPoissonKernel_le_mul_ballPoissonKernel_zero hx hy
  have hgn : 0 ≤ g y := hpos y (sphere_subset_closedBall y.property)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hk hgn

theorem sharp_harnack_complex_unit_ball {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (huc : ContinuousOn u (closedBall 0 1))
    (hpos : ∀z ∈ closedBall (0 : ℂ) 1, 0 ≤ u z) {z : ℂ} (hz : ‖z‖ < 1) :
    u z ≤ (1 + ‖z‖) / (1 - ‖z‖) * u 0 := by
  let e := Complex.orthonormalBasisOneI.repr
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := u ∘ e.symm
  have hmap (x : EuclideanSpace ℝ (Fin 2)) : ‖e.symm x‖ = ‖x‖ := e.symm.norm_map x
  have hv : HarmonicOnNhd v (ball 0 1) := by
    intro x hx
    apply (harmonicAt_comp_linearIsometryEquiv_right_iff e.symm).mpr
    apply hu
    simpa only [mem_ball_zero_iff, hmap] using hx
  have hvc : ContinuousOn v (closedBall 0 1) := huc.comp e.symm.continuous.continuousOn
    (fun x hx => by simpa only [mem_closedBall_zero_iff, hmap] using hx)
  have hvpos : ∀x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ v x := by
    intro x hx
    apply hpos
    simpa only [mem_closedBall_zero_iff, hmap] using hx
  have h := sharp_harnack_unit_ball (by norm_num : (2 : ℕ) ≠ 0) hv hvc hvpos
    (x := e z) (by simpa only [LinearIsometryEquiv.norm_map] using hz)
  simpa only [v, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
    map_zero, LinearIsometryEquiv.norm_map, Nat.reduceSub, pow_one] using h

#print axioms sharp_harnack_unit_ball
#print axioms sharp_harnack_complex_unit_ball

end Cantor.InverseSpectral.DirectCauchy
