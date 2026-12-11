module

public import Cantor.Operators.FiniteDenjoyGreenContinuity
public import Cantor.Operators.FiniteDenjoyGreenLowerRay
public import Cantor.Operators.RayGreenUniform

/-! # Actual bounded maximum-principle comparison for normalized Green kernels

All harmonicity, continuity, zero carrier values and ray sandwiches of
the actual Green function are discharged here. The numerical outer-circle
errors are explicit ordinary inequalities, to be supplied by proved
uniform ray limits and actual additive Martin normalization.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem normalizedGreen_error_le_on_boundedDenjoy {R y delta : ℝ} (hy : 0<y)
    (hdelta : 0≤delta) (hRy : R<y^2)
    (hM0 : ∀w∈sphere (0:ℂ) R,|D.finiteMartin w-(rayRoot 0 w).re|≤delta)
    (hMB : ∀w∈sphere (0:ℂ) R,|D.finiteMartin w-(rayRoot D.finalBandRayStart w).re|≤delta)
    (hG0 : ∀w∈sphere (0:ℂ) R,|(y/2)*rayGreen 0 (-(y^2)) w-(rayRoot 0 w).re|≤delta)
    (hGB : ∀w∈sphere (0:ℂ) R,|(y/2)*rayGreen D.finalBandRayStart (-(y^2)) w-
      (rayRoot D.finalBandRayStart w).re|≤delta)
    {z : ℂ} (hz : z∈closure (D.boundedDenjoyDomain R)) :
    |(y/2)*D.finiteDenjoyGreen (-(y^2)) z-D.finiteMartin z|≤2*delta := by
  let p : ℝ := -(y^2)
  have hp : p<0 := by dsimp [p];nlinarith
  have hpΩ := D.negative_mem_unboundedDenjoyDomain hp
  have hpnorm : ‖(p:ℂ)‖=y^2 := by
    simp only [p,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg y)]
  let U := D.boundedDenjoyDomain R
  have hnp : ∀w∈closure U,w≠(p:ℂ) := by
    intro w hw heq
    have hball : w∈closedBall (0:ℂ) R := closure_ball_subset_closedBall
      (closure_mono diff_subset hw)
    have hnorm : ‖w‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hball
    rw [heq,hpnorm] at hnorm
    linarith
  let u : ℂ→ℝ := fun w=>(y/2)*D.finiteDenjoyGreen p w-D.finiteMartin w
  have huc : ContinuousOn u (closure U) :=
    (((D.continuousOn_finiteDenjoyGreen hpΩ).mono hnp).const_mul (y/2)).sub D.continuous_finiteMartin.continuousOn
  have huh : HarmonicOnNhd u U := by
    intro w hw
    have hGw := D.harmonicOnNhd_finiteDenjoyGreen hpΩ w ⟨hw.2,hnp w (subset_closure hw)⟩
    have hMw := D.harmonicOnNhd_finiteMartin w (fun h=>hw.2 ⟨h.1,h.2⟩)
    convert! (hGw.const_smul (c := (y/2))).sub hMw using 1
  have hfront : ∀w∈frontier U,u w≤2*delta ∧ -u w≤2*delta := by
    intro w hw
    by_cases hwE : w∈D.complexFiniteBands
    · have hGzero := D.finiteDenjoyGreen_eq_zero_on_carrier p hwE
      have hMzero := D.finiteMartin_zero_on_spectrum ⟨hwE.1,hwE.2⟩
      dsimp only [u]
      rw [hGzero,hMzero,mul_zero,sub_zero,neg_zero]
      exact ⟨by positivity,by positivity⟩
    · have hwball : w∈closedBall (0:ℂ) R := closure_ball_subset_closedBall
        (closure_mono diff_subset (frontier_subset_closure hw))
      have hwout : w∉ball (0:ℂ) R := fun hwin=>
        ((D.isOpen_boundedDenjoyDomain R).frontier_eq.subset hw).2 ⟨hwin,hwE⟩
      have hwsphere : w∈sphere (0:ℂ) R :=
        mem_sphere.mpr (le_antisymm (mem_closedBall.mp hwball) (not_lt.mp hwout))
      have hwp := hnp w (frontier_subset_closure hw)
      have hlow := mul_le_mul_of_nonneg_left (D.rayGreen_zero_le_finiteDenjoyGreen hp hwp) (half_pos hy).le
      have hhigh := mul_le_mul_of_nonneg_left (D.finiteDenjoyGreen_le_rayGreen hpΩ hwp) (half_pos hy).le
      have h0 := abs_le.mp (hM0 w hwsphere)
      have hB := abs_le.mp (hMB w hwsphere)
      have hg0 := abs_le.mp (hG0 w hwsphere)
      have hgB := abs_le.mp (hGB w hwsphere)
      dsimp only [u]
      constructor <;> dsimp only [p] at * <;> linarith
  have hupper := huh.subharmonicOn.le_of_le_frontier (D.isOpen_boundedDenjoyDomain R)
    (D.isBounded_boundedDenjoyDomain R) huc (harmonicOnNhd_const (2*delta)) continuousOn_const
    (fun w hw=>(hfront w hw).1) z hz
  have hlower := huh.neg.subharmonicOn.le_of_le_frontier (D.isOpen_boundedDenjoyDomain R)
    (D.isBounded_boundedDenjoyDomain R) huc.neg (harmonicOnNhd_const (2*delta)) continuousOn_const
    (fun w hw=>(hfront w hw).2) z hz
  change -u z≤2*delta at hlower
  change |u z|≤2*delta
  exact abs_le.mpr ⟨by linarith,hupper⟩

#print axioms normalizedGreen_error_le_on_boundedDenjoy

end Cantor.InverseSpectral.Realization.FiniteGapData
