module

public import Cantor.Operators.NormalizedGreenComparison

/-! # Exact Martin limit of the actual unbounded finite Denjoy Green function

The pole tends to negative infinity. Actual ray Green kernels bound the
actual Denjoy Green function from both sides. Uniform ray asymptotics on
a large sphere and the actual additive normalization of the constructed
Martin function supply every boundary estimate. The bounded maximum
principle gives the exact limit, with factor y/2 and no Martin oracle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_scaled_finiteDenjoyGreen (z : ℂ) :
    Tendsto (fun y : ℝ=>(y/2)*D.finiteDenjoyGreen (-(y^2)) z)
      atTop (𝓝 (D.finiteMartin z)) := by
  by_cases hzE : z∈D.complexFiniteBands
  · have hMzero := D.finiteMartin_zero_on_spectrum ⟨hzE.1,hzE.2⟩
    simpa only [D.finiteDenjoyGreen_eq_zero_on_carrier _ hzE,mul_zero,hMzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(0:ℝ)) atTop (𝓝 0))
  · apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    let delta := epsilon/4
    have hdelta : 0<delta := by dsimp [delta];positivity
    have htail0 := Metric.tendsto_nhds.mp (D.tendsto_finiteMartin_sub_rayMartin 0) delta hdelta
    have htailB := Metric.tendsto_nhds.mp (D.tendsto_finiteMartin_sub_rayMartin D.finalBandRayStart) delta hdelta
    rw [hasBasis_cobounded_norm.eventually_iff] at htail0 htailB
    obtain ⟨A0,-,hA0⟩ := htail0
    obtain ⟨AB,-,hAB⟩ := htailB
    let R := |A0|+|AB|+‖z‖+1
    have hR : 0<R := by dsimp [R];positivity
    have hzR : ‖z‖<R := by dsimp [R];linarith [abs_nonneg A0,abs_nonneg AB]
    have hA0R : A0<R := by dsimp [R];linarith [le_abs_self A0,abs_nonneg AB,norm_nonneg z]
    have hABR : AB<R := by dsimp [R];linarith [le_abs_self AB,abs_nonneg A0,norm_nonneg z]
    have hM0 : ∀w∈sphere (0:ℂ) R,|D.finiteMartin w-(rayRoot 0 w).re|≤delta := by
      intro w hw
      have hnorm : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
      have h := hA0 (show A0≤‖w‖ by rw [hnorm];exact hA0R.le)
      exact le_of_lt (by simpa only [Real.dist_eq,sub_zero] using h)
    have hMB : ∀w∈sphere (0:ℂ) R,|D.finiteMartin w-(rayRoot D.finalBandRayStart w).re|≤delta := by
      intro w hw
      have hnorm : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
      have h := hAB (show AB≤‖w‖ by rw [hnorm];exact hABR.le)
      exact le_of_lt (by simpa only [Real.dist_eq,sub_zero] using h)
    have hRay0 := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_scaled_rayGreen (B:=0) (by norm_num) hR.le) delta hdelta
    have hRayB := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_scaled_rayGreen D.finalBandRayStart_pos.le hR.le) delta hdelta
    filter_upwards [hRay0,hRayB,eventually_ge_atTop (max 1 (R+1))] with y hy0 hyB hy
    have hy1 : 1≤y := (le_max_left _ _).trans hy
    have hyR : R+1≤y := (le_max_right _ _).trans hy
    have hypos : 0<y := zero_lt_one.trans_le hy1
    have hRy : R<y^2 := by nlinarith [sq_nonneg (y-1)]
    have hG0 : ∀w∈sphere (0:ℂ) R,|(y/2)*rayGreen 0 (-(y^2)) w-(rayRoot 0 w).re|≤delta := by
      intro w hw
      have h := hy0 w (sphere_subset_closedBall hw)
      exact le_of_lt (by simpa only [Real.dist_eq,abs_sub_comm] using h)
    have hGB : ∀w∈sphere (0:ℂ) R,|(y/2)*rayGreen D.finalBandRayStart (-(y^2)) w-
        (rayRoot D.finalBandRayStart w).re|≤delta := by
      intro w hw
      have h := hyB w (sphere_subset_closedBall hw)
      exact le_of_lt (by simpa only [Real.dist_eq,abs_sub_comm] using h)
    have hzU : z∈D.boundedDenjoyDomain R := ⟨by simpa only [mem_ball,dist_zero_right] using hzR,hzE⟩
    have herr := D.normalizedGreen_error_le_on_boundedDenjoy hypos hdelta.le hRy hM0 hMB hG0 hGB
      (subset_closure hzU)
    rw [Real.dist_eq]
    apply lt_of_le_of_lt herr
    dsimp [delta]
    linarith

#print axioms tendsto_scaled_finiteDenjoyGreen

end Cantor.InverseSpectral.Realization.FiniteGapData
