module

public import Cantor.InverseSpectral.Realization.ReflectionlessBoundary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The sector estimate for the all-lower-endpoint divisor

For the paper's chosen endpoint divisor `mu_j=a_j`, the phase is zero in
every gap and one half on the proposed spectrum. It is therefore bounded
by one half globally. The constructed Krein function maps the upper
half-plane into the closed first quadrant; its square and negative inverse
square are genuine Pick functions.

The final inequality gives an explicit positive harmonic majorant of the
4/3 power. This is the analytic input for the stronger-than-L¹ boundary
integrability route, rather than an assumed pure-AC conclusion.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Set Complex MeasureTheory TauCeti
open scoped NNReal ENNReal

theorem endpointPhase_eq {ι : Type*} (E : Set ℝ) (a : ι → ℝ) (t : ℝ) :
    dirichletPhase E a a t = (by classical exact if t∈E then (1/2 : ℝ≥0) else 0) := by
  classical
  simp only [dirichletPhase, Ioo_self, iUnion_empty, mem_empty_iff_false, ite_false]

theorem endpointPhase_le_half {ι : Type*} (E : Set ℝ) (a : ι → ℝ) (t : ℝ) :
    dirichletPhase E a a t ≤ 1/2 := by
  classical
  rw [endpointPhase_eq]
  split_ifs <;> norm_num

theorem phaseMeasure_le_half_volume {xi : ℝ → ℝ≥0} (hxi : ∀ t, xi t ≤ 1/2) :
    phaseMeasure xi ≤ ((1/2 : ℝ≥0) : ℝ≥0∞) • volume := by
  have h : (fun t => (xi t : ℝ≥0∞)) ≤ᵐ[volume]
      (fun _ : ℝ => ((1/2 : ℝ≥0) : ℝ≥0∞)) := by
    filter_upwards [] with t
    exact_mod_cast hxi t
  exact (withDensity_mono h).trans_eq (withDensity_const _)

theorem doubled_phaseMeasure_le_volume {xi : ℝ → ℝ≥0} (hxi : ∀ t, xi t ≤ 1/2) :
    (2 : ℝ≥0∞) • phaseMeasure xi ≤ volume := by
  have hhalf := phaseMeasure_le_half_volume hxi
  have h : (2 : ℝ≥0∞) • phaseMeasure xi ≤
      (2 : ℝ≥0∞) • (((1/2 : ℝ≥0) : ℝ≥0∞) • volume) := by
    intro s
    simpa only [Measure.smul_apply, smul_eq_mul] using
      mul_le_mul (le_refl (2 : ℝ≥0∞)) (hhalf s) bot_le bot_le
  have hscalar : (2 : ℝ≥0∞)*((1/2 : ℝ≥0) : ℝ≥0∞) = 1 := by
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  simpa only [smul_smul, hscalar, one_smul] using h

theorem kreinLogarithm_double (nu : Measure ℝ) (z : ℂ) :
    kreinLogarithm ((2 : ℝ≥0∞) • nu) z = (2 : ℂ)*kreinLogarithm nu z := by
  simp only [kreinLogarithm, integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul,
    Complex.ofReal_ofNat]

theorem endpointLogarithm_im_mem_Icc {xi : ℝ → ℝ≥0} (hxi : ∀ t, xi t ≤ 1/2)
    {z : ℂ} (hz : 0<z.im) :
    (kreinLogarithm (phaseMeasure xi) z).im ∈ Icc 0 (Real.pi/2) := by
  have h := kreinLogarithm_im_mem_Icc (doubled_phaseMeasure_le_volume hxi) hz
  have heq : (kreinLogarithm ((2 : ℝ≥0∞) • phaseMeasure xi) z).im =
      2*(kreinLogarithm (phaseMeasure xi) z).im := by
    rw [kreinLogarithm_double]
    simp
  rw [heq] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem endpointKrein_re_nonneg {xi : ℝ → ℝ≥0} (hxi : ∀ t, xi t ≤ 1/2)
    {z : ℂ} (hz : 0<z.im) : 0 ≤ (kreinFunction (phaseMeasure xi) z).re := by
  have h := endpointLogarithm_im_mem_Icc hxi hz
  rw [kreinFunction, Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨by linarith [h.1, Real.pi_pos], h.2⟩

theorem endpointKrein_square_im_nonneg {xi : ℝ → ℝ≥0} (hxi : ∀ t, xi t ≤ 1/2)
    {z : ℂ} (hz : 0<z.im) : 0 ≤ ((kreinFunction (phaseMeasure xi) z)^2).im := by
  have hre := endpointKrein_re_nonneg hxi hz
  have him := kreinFunction_im_nonneg (phaseMeasure_le_volume (fun t =>
    (hxi t).trans (by norm_num))) hz
  rw [pow_two, Complex.mul_im]
  exact add_nonneg (mul_nonneg hre him) (mul_nonneg him hre)

theorem endpointKrein_neg_inv_square_im_nonneg {xi : ℝ → ℝ≥0}
    (hxi : ∀ t, xi t ≤ 1/2) {z : ℂ} (hz : 0<z.im) :
    0 ≤ (-((kreinFunction (phaseMeasure xi) z)^2)⁻¹).im := by
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_nonneg (endpointKrein_square_im_nonneg hxi hz) (normSq_nonneg _)

/-- A concrete positive real-part majorant for the 4/3 power of an analytic
exponential whose argument lies in the first quadrant. -/
theorem norm_exp_rpow_four_thirds_le (u : ℂ) (hu : u.im ∈ Icc 0 (Real.pi/2)) :
    ‖Complex.exp u‖^(4/3 : ℝ) ≤
      2*(Complex.exp ((4/3 : ℂ)*u-(Real.pi/3 : ℂ)*I)).re := by
  let theta : ℝ := (4/3)*u.im-Real.pi/3
  have habs : |theta| ≤ Real.pi/3 := abs_le.mpr ⟨by dsimp [theta]; linarith [hu.1],
    by dsimp [theta]; linarith [hu.2]⟩
  have hcos : (1/2 : ℝ) ≤ Real.cos theta := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg theta)
      (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) habs
    simpa only [Real.cos_abs, Real.cos_pi_div_three] using h
  have hreal : (((4/3 : ℂ)*u-(Real.pi/3 : ℂ)*I)).re = (4/3 : ℝ)*u.re := by simp
  have himag : (((4/3 : ℂ)*u-(Real.pi/3 : ℂ)*I)).im = theta := by simp [theta]
  have hnorm : ‖Complex.exp u‖^(4/3 : ℝ) = Real.exp ((4/3 : ℝ)*u.re) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  rw [hnorm, Complex.exp_re, hreal, himag]
  nlinarith [Real.exp_pos ((4/3 : ℝ)*u.re)]

#print axioms endpointPhase_eq
#print axioms endpointPhase_le_half
#print axioms phaseMeasure_le_half_volume
#print axioms doubled_phaseMeasure_le_volume
#print axioms kreinLogarithm_double
#print axioms endpointLogarithm_im_mem_Icc
#print axioms endpointKrein_re_nonneg
#print axioms endpointKrein_square_im_nonneg
#print axioms endpointKrein_neg_inv_square_im_nonneg
#print axioms norm_exp_rpow_four_thirds_le

end Cantor.InverseSpectral.Realization
