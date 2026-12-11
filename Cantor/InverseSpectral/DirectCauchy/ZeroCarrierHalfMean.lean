module

public import Cantor.InverseSpectral.DirectCauchy.SubharmonicHalfMean
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # The genuine small-power local estimate at every point and scale

The actual zero-carrier harmonic function is pulled back by a similarity.
Its new carrier is the literal closed preimage; subharmonicity is derived
again there. Haar scaling gives the exact Jacobian and the integral over
the physical ball. No small-power subharmonicity or mean estimate is an
input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set MeasureTheory TauCeti InnerProductSpace
open scoped Topology Pointwise

theorem integral_sqrt_affine_ball {u : ℂ → ℝ} (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫w in ball (0 : ℂ) 1, Real.sqrt (u (c + R • w))) =
      (R^2)⁻¹ * ∫z in ball c R, Real.sqrt (u z) := by
  have htrans : (∫z in ball (0 : ℂ) R, Real.sqrt (u (c + z))) =
      ∫z in ball c R, Real.sqrt (u z) := by
    simpa only [zero_add, add_zero, add_comm] using!
      (setIntegral_ball_comp_add_right (μ := volume) (fun z : ℂ => Real.sqrt (u z)) 0 c R)
  have h : (∫w in ball (0 : ℂ) 1, Real.sqrt (u (c + R • w))) =
      (R^2)⁻¹ * ∫z in ball (0 : ℂ) R, Real.sqrt (u (c + z)) := by
    simpa only [smul_ball hR.ne', smul_zero, Real.norm_of_nonneg hR.le, mul_one,
      Complex.finrank_real_complex, smul_eq_mul, add_comm] using!
      (Measure.setIntegral_comp_smul_of_pos volume (fun z : ℂ => Real.sqrt (u (z + c)))
        (ball (0 : ℂ) 1) hR)
  exact h.trans (congrArg (fun v : ℝ => (R^2)⁻¹ * v) htrans)

theorem sqrt_value_le_local_integral_of_zero_carrier
    {K : Set ℂ} (hK : IsClosed K) {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (huc : ContinuousOn u (closedBall c R))
    (hu : HarmonicOnNhd u (ball c R \ K))
    (hn : ∀z ∈ closedBall c R, 0 ≤ u z)
    (hz : ∀z ∈ ball c R ∩ K, u z = 0) :
    Real.sqrt (u c) ≤ (16 / (Real.pi * R^2)) * ∫z in ball c R, Real.sqrt (u z) := by
  let T : ℂ → ℂ := fun w => c + R • w
  let f : ℂ → ℝ := u ∘ T
  have hTc : Continuous T := by
    simpa only [T] using! (continuous_const.add (continuous_id.const_smul R) :
      Continuous (fun w : ℂ => c + R • w))
  have hmap (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) : T w ∈ closedBall c R := by
    change dist (c + R • w) c ≤ R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    nlinarith
  have hmapOpen (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : T w ∈ ball c R := by
    change dist (c + R • w) c < R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    nlinarith
  have hfc : ContinuousOn f (closedBall 0 1) := huc.comp hTc.continuousOn hmap
  have hfn : ∀w ∈ closedBall (0 : ℂ) 1, 0 ≤ f w := fun w hw => hn _ (hmap w hw)
  have hfh : HarmonicOnNhd f (ball 0 1 \ T ⁻¹' K) := by
    intro w hw
    exact (harmonicAt_comp_const_add_smul_iff c hR.ne').mpr (hu _ ⟨hmapOpen w hw.1, hw.2⟩)
  have hfz : ∀w ∈ ball (0 : ℂ) 1 ∩ T ⁻¹' K, f w = 0 := by
    intro w hw
    exact hz _ ⟨hmapOpen w hw.1, hw.2⟩
  have hfs : SubharmonicOn f (ball 0 1) :=
    subharmonicOn_of_nonneg_zero_closed_carrier isOpen_ball (hK.preimage hTc)
      (hfc.mono ball_subset_closedBall) hfh
      (fun w hw => hfn w (ball_subset_closedBall hw)) hfz
  have h := sqrt_value_le_integral_sqrt_of_subharmonic hfs hfc hfn
  change Real.sqrt (u (c + R • (0 : ℂ))) ≤
    (16 / Real.pi) * ∫w in ball (0 : ℂ) 1, Real.sqrt (u (c + R • w)) at h
  rw [smul_zero, add_zero, integral_sqrt_affine_ball c hR] at h
  convert h using 1 <;> ring

#print axioms integral_sqrt_affine_ball
#print axioms sqrt_value_le_local_integral_of_zero_carrier

end Cantor.InverseSpectral.DirectCauchy
