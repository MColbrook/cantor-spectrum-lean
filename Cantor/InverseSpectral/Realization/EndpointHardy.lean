module

public import Cantor.InverseSpectral.Realization.EndpointSector
public import TauCeti.Analysis.Fourier.Hardy.HarmonicMajorant
public import TauCeti.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# A genuine Hardy estimate for the endpoint sector

For an actual holomorphic logarithm with imaginary part between zero and
pi/2, its exponential has uniformly bounded circle means of its 4/3 power
on the disk. Its analytic 2/3 power is the actual disk function of an H²
boundary function, constructed by the canonical harmonic-majorant theorem.

These are norm/Hardy theorems for constructed analytic functions. No spectral
measure absolute-continuity conclusion is built into their hypotheses.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Set Metric TauCeti
open scoped Topology NNReal ENNReal

def sectorMajorant (U : ℂ → ℂ) (w : ℂ) : ℝ :=
  2*(Complex.exp ((4/3 : ℂ)*U w-(Real.pi/3 : ℂ)*I)).re

theorem harmonicOnNhd_sectorMajorant {U : ℂ → ℂ}
    (hU : DifferentiableOn ℂ U (ball 0 1)) :
    InnerProductSpace.HarmonicOnNhd (sectorMajorant U) (ball 0 1) := by
  have hW : DifferentiableOn ℂ (fun w => Complex.exp ((4/3 : ℂ)*U w-(Real.pi/3 : ℂ)*I))
      (ball 0 1) := ((hU.const_mul (4/3 : ℂ)).sub_const _).cexp
  have hre : InnerProductSpace.HarmonicOnNhd
      (fun w => (Complex.exp ((4/3 : ℂ)*U w-(Real.pi/3 : ℂ)*I)).re) (ball 0 1) := by
    intro w hw
    exact (hW.analyticAt (isOpen_ball.mem_nhds hw)).harmonicAt_re
  have heq : sectorMajorant U = (2 : ℝ) •
      (fun w => (Complex.exp ((4/3 : ℂ)*U w-(Real.pi/3 : ℂ)*I)).re) := by
    ext w
    simp only [sectorMajorant, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact hre.const_smul

/-- Exact rational-power identity used in the sector Hardy construction. -/
theorem norm_exp_two_thirds_sq (u : ℂ) :
    ‖Complex.exp ((2/3 : ℂ)*u)‖^2 = ‖Complex.exp u‖^(4/3 : ℝ) := by
  have hre : (((2/3 : ℂ)*u)).re = (2/3 : ℝ)*u.re := by simp
  rw [Complex.norm_exp, hre, pow_two, ← Real.exp_add, Complex.norm_exp,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- Uniform circle-mean H^(4/3) bound, with an explicit actual harmonic
majorant. In particular this is stronger than merely finite boundary limits. -/
theorem circleAverage_norm_exp_rpow_four_thirds_le {U : ℂ → ℂ}
    (hU : DifferentiableOn ℂ U (ball 0 1))
    (hstrip : ∀ w∈ball (0 : ℂ) 1, (U w).im ∈ Icc 0 (Real.pi/2))
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Real.circleAverage (fun w => ‖Complex.exp (U w)‖^(4/3 : ℝ)) 0 r ≤ sectorMajorant U 0 := by
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 :=
    closedBall_subset_ball (by simpa only [abs_of_nonneg hr0] using hr1)
  have hnorm : (fun w => ‖Complex.exp (U w)‖^(4/3 : ℝ)) =
      fun w => Real.exp ((4/3 : ℝ)*(U w).re) := by
    funext w
    rw [Complex.norm_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hcont : ContinuousOn (fun w => ‖Complex.exp (U w)‖^(4/3 : ℝ)) (ball 0 1) := by
    rw [hnorm]
    exact Real.continuous_exp.comp_continuousOn
      ((Complex.continuous_re.comp_continuousOn hU.continuousOn).const_mul _)
  exact circleAverage_le_of_harmonic_majorant
    ((hcont.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable')
    ((harmonicOnNhd_sectorMajorant hU).mono hsub)
    (fun w hw => norm_exp_rpow_four_thirds_le _ (hstrip w (hsub (sphere_subset_closedBall hw))))

/-- The analytic 2/3 power of a first-quadrant exponential is genuinely an
H² disk function; its boundary function is constructed, not assumed. -/
theorem exists_hardy_two_thirds_exp {U : ℂ → ℂ}
    (hU : DifferentiableOn ℂ U (ball 0 1))
    (hstrip : ∀ w∈ball (0 : ℂ) 1, (U w).im ∈ Icc 0 (Real.pi/2)) :
    ∃ x : HardySpace, EqOn (fun w => Complex.exp ((2/3 : ℂ)*U w)) x.diskFunction (ball 0 1) ∧
      ‖x‖^2 ≤ sectorMajorant U 0 := by
  apply HardySpace.exists_eqOn_diskFunction_of_harmonic_majorant ((hU.const_mul (2/3 : ℂ)).cexp)
    (harmonicOnNhd_sectorMajorant hU)
  intro w hw
  rw [norm_exp_two_thirds_sq]
  exact norm_exp_rpow_four_thirds_le _ (hstrip w hw)

/-- The actual endpoint logarithm transported from the upper half-plane to
the unit disk by the inverse Cayley map. -/
def endpointCayleyLog (xi : ℝ → ℝ≥0) (w : ℂ) : ℂ :=
  kreinLogarithm (phaseMeasure xi) (I*(1+w)/(1-w))

theorem differentiableOn_endpointCayleyLog {xi : ℝ → ℝ≥0} (hxi : ∀ t, xi t ≤ 1/2) :
    DifferentiableOn ℂ (endpointCayleyLog xi) (ball 0 1) :=
  (differentiableOn_kreinLogarithm (poissonFinite_of_le_volume
    (phaseMeasure_le_volume fun t => (hxi t).trans (by norm_num)))).comp_I_mul_one_add_div_one_sub

theorem endpointCayleyLog_im_mem_Icc {xi : ℝ → ℝ≥0} (hxi : ∀ t, xi t ≤ 1/2)
    {w : ℂ} (hw : w∈ball (0 : ℂ) 1) :
    (endpointCayleyLog xi w).im ∈ Icc 0 (Real.pi/2) :=
  endpointLogarithm_im_mem_Icc hxi (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)

/-- Actual H^(4/3) circle-mean estimate for the constructed endpoint Krein
function under Cayley; no abstract analytic function is left to construct. -/
theorem circleAverage_endpointKrein_rpow_le {xi : ℝ → ℝ≥0}
    (hxi : ∀ t, xi t ≤ 1/2) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Real.circleAverage (fun w =>
      ‖kreinFunction (phaseMeasure xi) (I*(1+w)/(1-w))‖^(4/3 : ℝ)) 0 r ≤
      sectorMajorant (endpointCayleyLog xi) 0 :=
  circleAverage_norm_exp_rpow_four_thirds_le (differentiableOn_endpointCayleyLog hxi)
    (fun _ hw => endpointCayleyLog_im_mem_Icc hxi hw) hr0 hr1

/-- A genuine H² boundary function for the analytic 2/3 power of the actual
constructed endpoint Krein function in disk coordinates. -/
theorem exists_hardy_endpointKrein_two_thirds {xi : ℝ → ℝ≥0}
    (hxi : ∀ t, xi t ≤ 1/2) :
    ∃ x : HardySpace, EqOn (fun w => Complex.exp ((2/3 : ℂ)*endpointCayleyLog xi w))
      x.diskFunction (ball 0 1) ∧ ‖x‖^2 ≤ sectorMajorant (endpointCayleyLog xi) 0 :=
  exists_hardy_two_thirds_exp (differentiableOn_endpointCayleyLog hxi)
    (fun _ hw => endpointCayleyLog_im_mem_Icc hxi hw)

/-- The subtracted-kernel normalization makes the logarithm purely imaginary
at `i`, with no numerical approximation. -/
theorem kreinLogarithm_I_re_zero (nu : MeasureTheory.Measure ℝ) :
    (kreinLogarithm nu I).re = 0 := by
  exact (re_eq_of_eq_subtractedResolventKernel_add (F := kreinLogarithm nu)
    (a := 0) (b := 0) (nu := nu) (by
      intro z hz
      simp only [Complex.ofReal_zero, zero_add, zero_mul, kreinLogarithm])).symm

theorem norm_kreinFunction_I_eq_one (nu : MeasureTheory.Measure ℝ) :
    ‖kreinFunction nu I‖ = 1 := by
  simp only [kreinFunction, Complex.norm_exp, kreinLogarithm_I_re_zero, Real.exp_zero]

theorem sectorMajorant_endpointCayleyLog_zero_le_two (xi : ℝ → ℝ≥0) :
    sectorMajorant (endpointCayleyLog xi) 0 ≤ 2 := by
  have hre : (((4/3 : ℂ)*endpointCayleyLog xi 0-(Real.pi/3 : ℂ)*I)).re = 0 := by
    simp [endpointCayleyLog, kreinLogarithm_I_re_zero]
  rw [sectorMajorant, Complex.exp_re, hre, Real.exp_zero, one_mul]
  linarith [Real.cos_le_one (((4/3 : ℂ)*endpointCayleyLog xi 0-(Real.pi/3 : ℂ)*I)).im]

/-- Uniform normalized H^(4/3) bound with the exact universal constant two. -/
theorem circleAverage_endpointKrein_rpow_le_two {xi : ℝ → ℝ≥0}
    (hxi : ∀ t, xi t ≤ 1/2) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Real.circleAverage (fun w =>
      ‖kreinFunction (phaseMeasure xi) (I*(1+w)/(1-w))‖^(4/3 : ℝ)) 0 r ≤ 2 :=
  (circleAverage_endpointKrein_rpow_le hxi hr0 hr1).trans
    (sectorMajorant_endpointCayleyLog_zero_le_two xi)

theorem exists_hardy_endpointKrein_two_thirds_norm_le_two {xi : ℝ → ℝ≥0}
    (hxi : ∀ t, xi t ≤ 1/2) :
    ∃ x : HardySpace, EqOn (fun w => Complex.exp ((2/3 : ℂ)*endpointCayleyLog xi w))
      x.diskFunction (ball 0 1) ∧ ‖x‖^2 ≤ 2 := by
  obtain ⟨x,hx,hbound⟩ := exists_hardy_endpointKrein_two_thirds hxi
  exact ⟨x,hx,hbound.trans (sectorMajorant_endpointCayleyLog_zero_le_two xi)⟩

#print axioms harmonicOnNhd_sectorMajorant
#print axioms norm_exp_two_thirds_sq
#print axioms circleAverage_norm_exp_rpow_four_thirds_le
#print axioms exists_hardy_two_thirds_exp
#print axioms differentiableOn_endpointCayleyLog
#print axioms endpointCayleyLog_im_mem_Icc
#print axioms circleAverage_endpointKrein_rpow_le
#print axioms exists_hardy_endpointKrein_two_thirds
#print axioms kreinLogarithm_I_re_zero
#print axioms norm_kreinFunction_I_eq_one
#print axioms sectorMajorant_endpointCayleyLog_zero_le_two
#print axioms circleAverage_endpointKrein_rpow_le_two
#print axioms exists_hardy_endpointKrein_two_thirds_norm_le_two

end Cantor.InverseSpectral.Realization
