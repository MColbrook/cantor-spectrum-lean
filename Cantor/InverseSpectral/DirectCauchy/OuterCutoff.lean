module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyGreenSourceBound

/-! # An actual smooth outer boundary cutoff and its annular source

The canonical smooth bump has inner radius one and outer radius two.
Its complement is zero on the inner disk and one outside the outer disk.
The actual Laplacian is integrable and supported in the physical annulus.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set Filter MeasureTheory TauCeti InnerProductSpace
open scoped Topology Laplacian ContDiff

def denjoyOuterBump : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩

def denjoyOuterCutoff (z : ℂ) : ℝ := 1-denjoyOuterBump z

theorem contDiff_denjoyOuterCutoff : ContDiff ℝ ∞ denjoyOuterCutoff :=
  contDiff_const.sub denjoyOuterBump.contDiff

theorem denjoyOuterCutoff_bounds (z : ℂ) : 0 ≤ denjoyOuterCutoff z ∧ denjoyOuterCutoff z ≤ 1 := by
  have h0 := denjoyOuterBump.nonneg' z
  have h1 : denjoyOuterBump z ≤ 1 := denjoyOuterBump.le_one
  dsimp only [denjoyOuterCutoff]
  constructor <;> linarith

theorem denjoyOuterCutoff_zero_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : denjoyOuterCutoff z=0 := by
  have h := denjoyOuterBump.one_of_mem_closedBall
    (by simpa only [mem_closedBall_zero_iff,denjoyOuterBump] using! hz)
  dsimp only [denjoyOuterCutoff]
  rw [h,sub_self]

theorem denjoyOuterCutoff_one_of_two_le {z : ℂ} (hz : 2 ≤ ‖z‖) : denjoyOuterCutoff z=1 := by
  have h := denjoyOuterBump.zero_of_le_dist
    (by simpa only [dist_zero_right,denjoyOuterBump] using! hz)
  dsimp only [denjoyOuterCutoff]
  rw [h,sub_zero]

theorem laplacian_denjoyOuterCutoff (z : ℂ) :
    Δ denjoyOuterCutoff z = -Δ (denjoyOuterBump : ℂ → ℝ) z := by
  change Δ ((fun _ : ℂ => (1 : ℝ))-(denjoyOuterBump : ℂ → ℝ)) z = _
  rw [(show ContDiffAt ℝ 2 (fun _ : ℂ => (1 : ℝ)) z from contDiffAt_const).laplacian_sub
    (show ContDiffAt ℝ 2 (denjoyOuterBump : ℂ → ℝ) z from denjoyOuterBump.contDiffAt)]
  simp only [laplacian_const,Pi.zero_apply,zero_sub]

theorem laplacian_denjoyOuterCutoff_eventually_zero {z : ℂ} (hz : ‖z‖ < 1) :
    ∀ᶠw in 𝓝 z, Δ denjoyOuterCutoff w=0 := by
  have heq : denjoyOuterCutoff =ᶠ[𝓝 z] (0 : ℂ → ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact denjoyOuterCutoff_zero_of_norm_le (mem_ball_zero_iff.mp hw).le
  filter_upwards [laplacian_congr_nhds heq] with w hw
  change Δ denjoyOuterCutoff w = Δ (fun _ : ℂ => (0 : ℝ)) w at hw
  simpa only [laplacian_const,Pi.zero_apply] using hw

theorem laplacian_denjoyOuterCutoff_source {z : ℂ} (hz : Δ denjoyOuterCutoff z ≠ 0) :
    1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  constructor
  · by_contra hn
    exact hz (laplacian_denjoyOuterCutoff_eventually_zero (lt_of_not_ge hn)).self_of_nhds
  · have hB : Δ (denjoyOuterBump : ℂ → ℝ) z ≠ 0 := by
      rw [laplacian_denjoyOuterCutoff] at hz
      exact neg_ne_zero.mp hz
    have hs := tsupport_laplacian_subset (denjoyOuterBump : ℂ → ℝ) (subset_tsupport _ hB)
    rw [denjoyOuterBump.tsupport_eq] at hs
    exact mem_closedBall_zero_iff.mp hs

theorem integrable_laplacian_denjoyOuterCutoff : Integrable (Δ denjoyOuterCutoff) := by
  have hc : Continuous (Δ denjoyOuterCutoff) :=
    (contDiff_denjoyOuterCutoff.of_le (by simp)).continuous_laplacian
  have hs : tsupport (Δ denjoyOuterCutoff) ⊆ closedBall (0 : ℂ) 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    exact mem_closedBall_zero_iff.mpr (laplacian_denjoyOuterCutoff_source hz).2
  have hcompact : HasCompactSupport (Δ denjoyOuterCutoff) :=
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_tsupport _) hs
  exact hc.integrable_of_hasCompactSupport hcompact

#print axioms contDiff_denjoyOuterCutoff
#print axioms denjoyOuterCutoff_bounds
#print axioms denjoyOuterCutoff_zero_of_norm_le
#print axioms denjoyOuterCutoff_one_of_two_le
#print axioms laplacian_denjoyOuterCutoff
#print axioms laplacian_denjoyOuterCutoff_eventually_zero
#print axioms laplacian_denjoyOuterCutoff_source
#print axioms integrable_laplacian_denjoyOuterCutoff

end Cantor.InverseSpectral.DirectCauchy
