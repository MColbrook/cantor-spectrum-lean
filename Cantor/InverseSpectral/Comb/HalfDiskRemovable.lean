module

public import TauCeti.Analysis.Complex.Conformal.Reflection.Line
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
import all Mathlib.Basic.Complex.Basic

/-! # A bounded real-boundary half-disk map extends across its puncture

Actual Schwarz reflection constructs a bounded holomorphic punctured
disk map. Mathlib's removable-singularity theorem constructs its value
at the puncture. The genuine Schwarz estimate then gives a uniform
modulus at that value. No boundary value at the puncture is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter Metric Set TauCeti Function
open scoped Topology ComplexConjugate

theorem exists_bounded_halfDisk_extension {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hfc : ContinuousOn f {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im ∧ z ≠ 0})
    (hfd : DifferentiableOn ℂ f {z : ℂ | ‖z‖ < r ∧ 0 < z.im})
    (hreal : ∀z : ℂ,‖z‖ < r → z ≠ 0 → z.im = 0 → (f z).im = 0)
    (hbound : ∀z : ℂ,‖z‖ < r → 0 ≤ z.im → z ≠ 0 → ‖f z‖ ≤ M) :
    ∃g : ℂ → ℂ,DifferentiableOn ℂ g (ball 0 r) ∧
      (∀z∈ball (0:ℂ) r,‖g z‖ ≤ M) ∧
      EqOn g f {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im ∧ z ≠ 0} ∧
      ∀z∈ball (0:ℂ) r,‖g z-g 0‖ ≤ (2*M/r)*‖z‖ := by
  let U : Set ℂ := ball 0 r \ {(0:ℂ)}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  let F : ℂ → ℂ := lineSchwarzReflection 0 1 0 1 f
  have hFd : DifferentiableOn ℂ F U := by
    apply differentiableOn_lineSchwarzReflection_of_symmetric hU
    · intro z hz
      simp only [sub_zero,div_one,zero_add,one_mul]
      exact ⟨by simpa only [mem_ball,dist_zero_right,norm_conj] using hz.1,
        by simpa only [mem_singleton_iff,map_eq_zero] using hz.2⟩
    · apply hfc.mono
      intro z hz
      have hzi : 0 ≤ ((z-0)/1).im := hz.2
      exact ⟨by simpa only [mem_ball,dist_zero_right] using hz.1.1,
        by simpa only [sub_zero,div_one] using hzi,hz.1.2⟩
    · apply hfd.mono
      intro z hz
      have hzi : 0 < ((z-0)/1).im := hz.2
      exact ⟨by simpa only [mem_ball,dist_zero_right] using hz.1.1,
        by simpa only [sub_zero,div_one] using hzi⟩
    · intro z hz hzi
      simpa only [sub_zero,div_one] using hreal z
        (by simpa only [mem_ball,dist_zero_right] using hz.1) hz.2
        (by simpa only [sub_zero,div_one] using hzi)
  have hFbound (z : ℂ) (hz : z ∈ U) : ‖F z‖ ≤ M := by
    have hzn : ‖z‖ < r := by simpa only [mem_ball,dist_zero_right] using hz.1
    by_cases hzi : 0 ≤ z.im
    · rw [show F z = f z from lineSchwarzReflection_of_coord_im_nonneg f
        (by simp) (by simp) (by simpa only [sub_zero,div_one] using hzi)]
      exact hbound z hzn hzi hz.2
    · rw [show F z = conj (f (conj z)) by
        dsimp only [F]
        rw [lineSchwarzReflection_of_coord_im_neg f
          (by simpa only [sub_zero,div_one] using lt_of_not_ge hzi)]
        simp only [sub_zero,div_one,zero_add,one_mul]]
      rw [norm_conj]
      exact hbound (conj z) (by simpa only [norm_conj] using hzn)
        (by simpa only [Complex.conj_im] using neg_nonneg.mpr (le_of_not_ge hzi))
        (by
          have hz0 : z ≠ 0 := hz.2
          intro heq
          apply hz0
          simpa only [map_zero,starRingEnd_self_apply] using congrArg (starRingEnd ℂ) heq)
  have hbdd : BddAbove (norm ∘ F '' (ball (0:ℂ) r \ {(0:ℂ)})) := by
    refine ⟨M,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hFbound z hz
  let g : ℂ → ℂ := update F 0 (limUnder (𝓝[≠] (0:ℂ)) F)
  have hgd : DifferentiableOn ℂ g (ball 0 r) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr) hFd hbdd
  have hgF (z : ℂ) (hz : z ≠ 0) : g z = F z := by
    exact Function.update_of_ne hz _ _
  have hzero : ‖g 0‖ ≤ M := by
    have hc : ContinuousAt (fun z => ‖g z‖) (0:ℂ) :=
      (hgd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt.norm
    apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0))
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hr),self_mem_nhdsWithin] with z hz hz0
    rw [hgF z hz0]
    exact hFbound z ⟨hz,hz0⟩
  have hgb (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : ‖g z‖ ≤ M := by
    by_cases hz0 : z = 0
    · simpa only [hz0] using hzero
    · rw [hgF z hz0]
      exact hFbound z ⟨hz,hz0⟩
  refine ⟨g,hgd,hgb,?_,?_⟩
  · intro z hz
    rw [hgF z hz.2.2]
    exact lineSchwarzReflection_of_coord_im_nonneg f (by simp) (by simp)
      (by simpa only [sub_zero,div_one] using hz.2.1)
  · intro z hz
    have hmaps : MapsTo g (ball (0:ℂ) r) (closedBall (g 0) (2*M)) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hgb w hw,hzero])
    simpa only [dist_eq_norm,sub_zero] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hmaps hz

#print axioms exists_bounded_halfDisk_extension

end Cantor.InverseSpectral.Comb
