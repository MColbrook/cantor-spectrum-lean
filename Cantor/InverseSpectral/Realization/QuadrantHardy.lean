module

public import Cantor.InverseSpectral.Realization.EndpointHardy
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Genuine radial H^(4/3) bounds for arbitrary analytic quadrant functions

This reuses the already checked generic logarithmic-sector majorant, not
an endpoint phase or a normalization at the disk centre. A unit complex
rotation is allowed, so the same result applies to both Weyl references.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Metric Set

theorem differentiableOn_log_of_quadrant {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀w∈ball (0 : ℂ) 1, 0<(F w).re) :
    DifferentiableOn ℂ (fun w => Complex.log (F w)) (ball 0 1) :=
  hF.clog (fun w hw => Complex.mem_slitPlane_iff.mpr (Or.inl (hre w hw)))

theorem log_im_mem_Icc_of_quadrant {F : ℂ → ℂ}
    (hre : ∀w∈ball (0 : ℂ) 1, 0<(F w).re)
    (him : ∀w∈ball (0 : ℂ) 1, 0≤(F w).im)
    {w : ℂ} (hw : w∈ball (0 : ℂ) 1) :
    (Complex.log (F w)).im ∈ Icc 0 (Real.pi/2) := by
  rw [Complex.log_im]
  exact ⟨Complex.arg_nonneg_iff.mpr (him w hw),
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl (hre w hw).le)⟩

theorem circleAverage_norm_quadrant_rpow_le {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀w∈ball (0 : ℂ) 1, 0<(F w).re)
    (him : ∀w∈ball (0 : ℂ) 1, 0≤(F w).im)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Real.circleAverage (fun w => ‖F w‖^(4/3 : ℝ)) 0 r ≤
      sectorMajorant (fun w => Complex.log (F w)) 0 := by
  have hsub : sphere (0 : ℂ) |r| ⊆ ball 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by
      simpa only [abs_of_nonneg hr0] using hr1))
  have heq : Real.circleAverage (fun w => ‖F w‖^(4/3 : ℝ)) 0 r =
      Real.circleAverage (fun w => ‖Complex.exp (Complex.log (F w))‖^(4/3 : ℝ)) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro w hw
    have hn : F w≠0 := by
      intro hz
      have h := hre w (hsub hw)
      simpa [hz] using h
    change ‖F w‖^(4/3 : ℝ)=‖Complex.exp (Complex.log (F w))‖^(4/3 : ℝ)
    rw [Complex.exp_log hn]
  rw [heq]
  exact circleAverage_norm_exp_rpow_four_thirds_le (differentiableOn_log_of_quadrant hF hre)
    (fun _ hw => log_im_mem_Icc_of_quadrant hre him hw) hr0 hr1

theorem sectorMajorant_log_quadrant_nonneg {F : ℂ → ℂ}
    (hre : ∀w∈ball (0 : ℂ) 1, 0<(F w).re)
    (him : ∀w∈ball (0 : ℂ) 1, 0≤(F w).im) :
    0≤sectorMajorant (fun w => Complex.log (F w)) 0 := by
  have hstrip := log_im_mem_Icc_of_quadrant hre him (w:=0) (by simp)
  exact (Real.rpow_nonneg (norm_nonneg _) _).trans (norm_exp_rpow_four_thirds_le _ hstrip)

theorem exists_circleAverage_norm_quadrant_bound {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀w∈ball (0 : ℂ) 1, 0<(F w).re)
    (him : ∀w∈ball (0 : ℂ) 1, 0≤(F w).im) :
    ∃C : ℝ, 0≤C ∧ ∀r : ℝ, 0≤r → r<1 →
      Real.circleAverage (fun w => ‖F w‖^(4/3 : ℝ)) 0 r≤C :=
  ⟨_,sectorMajorant_log_quadrant_nonneg hre him,
    fun _ hr0 hr1 => circleAverage_norm_quadrant_rpow_le hF hre him hr0 hr1⟩

theorem exists_circleAverage_norm_rotated_quadrant_bound {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (kappa : ℂ) (hkappa : ‖kappa‖=1)
    (hre : ∀w∈ball (0 : ℂ) 1, 0<(kappa*F w).re)
    (him : ∀w∈ball (0 : ℂ) 1, 0≤(kappa*F w).im) :
    ∃C : ℝ, 0≤C ∧ ∀r : ℝ, 0≤r → r<1 →
      Real.circleAverage (fun w => ‖F w‖^(4/3 : ℝ)) 0 r≤C := by
  obtain ⟨C,hC,hbound⟩ := exists_circleAverage_norm_quadrant_bound (hF.const_mul kappa) hre him
  refine ⟨C,hC,fun r hr0 hr1 => ?_⟩
  simpa only [norm_mul,hkappa,one_mul] using hbound r hr0 hr1

#print axioms differentiableOn_log_of_quadrant
#print axioms log_im_mem_Icc_of_quadrant
#print axioms circleAverage_norm_quadrant_rpow_le
#print axioms sectorMajorant_log_quadrant_nonneg
#print axioms exists_circleAverage_norm_quadrant_bound
#print axioms exists_circleAverage_norm_rotated_quadrant_bound

end Cantor.InverseSpectral.Realization
