module

public import Cantor.InverseSpectral.Realization.CircleDensity
public import Cantor.InverseSpectral.Realization.LpUniformAC
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import all Mathlib.Analysis.Complex.Circle

/-! # Absolute continuity of the actual Herglotz measure from H^(4/3)

The proof uses the explicitly constructed radial positive measures and their
genuine weak convergence, followed by Hölder's inequality and Portmanteau.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex MeasureTheory Metric Set Filter TauCeti
open scoped Real Topology ENNReal

theorem continuous_radial_circle {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Continuous (fun z : Circle => F ((r : ℂ)*z)) := by
  apply hF.continuousOn.comp_continuous (by fun_prop)
  intro z
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr0]
  exact hr1

theorem circleAverage_comp_real_mul (phi : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage (fun z => phi ((r : ℂ)*z)) 0 1 = Real.circleAverage phi 0 r := by
  simp only [Real.circleAverage_def]
  congr 2
  ext theta
  simp [circleMap]

theorem radial_moment_le_circleAverage {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    (∫⁻ z : Circle, (ENNReal.ofReal (F ((r : ℂ)*z)).re)^(4/3 : ℝ)
      ∂normalizedCircleMeasure) ≤
    ENNReal.ofReal (Real.circleAverage (fun w => ‖F w‖^(4/3 : ℝ)) 0 r) := by
  have hc := continuous_radial_circle hF hr0 hr1
  have hi : Integrable (fun z : Circle => ‖F ((r : ℂ)*z)‖^(4/3 : ℝ)) normalizedCircleMeasure :=
    (hc.norm.rpow_const (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫⁻ z : Circle, ENNReal.ofReal (‖F ((r : ℂ)*z)‖^(4/3 : ℝ))
        ∂normalizedCircleMeasure := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)) (by norm_num)
    _ = ENNReal.ofReal (∫ z : Circle, ‖F ((r : ℂ)*z)‖^(4/3 : ℝ)
        ∂normalizedCircleMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
    _ = _ := by
      exact congrArg ENNReal.ofReal ((integral_normalizedCircleMeasure
        (phi := fun z => ‖F ((r : ℂ)*z)‖^(4/3 : ℝ))).trans
          (circleAverage_comp_real_mul (fun w => ‖F w‖^(4/3 : ℝ)) r))

/-- The actual representing measure is absolutely continuous when the
analytic function has a uniform 4/3 circle moment. -/
theorem herglotz_measure_absolutelyContinuous_of_uniform_moment {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ w∈ball (0 : ℂ) 1, 0≤(F w).re)
    {C : ℝ} (hbound : ∀ r : ℝ, 0≤r → r<1 →
      Real.circleAverage (fun w => ‖F w‖^(4/3 : ℝ)) 0 r ≤ C)
    {mu : FiniteMeasure Circle}
    (hrep : ∀ w∈ball (0 : ℂ) 1, F w=(mu : Measure Circle).herglotzTransform w+(F 0).im*I) :
    (mu : Measure Circle) ≪ normalizedCircleMeasure := by
  let density (n : ℕ) (z : Circle) := ENNReal.ofReal (F ((radialRadius n : ℂ)*z)).re
  have hdensity : ∀ n, (radialFiniteHerglotzMeasure F hF n : Measure Circle)=
      normalizedCircleMeasure.withDensity (density n) := by
    intro n
    exact circleDensityMeasure_eq_normalized_withDensity _
      (continuous_radial_circle hF (radialRadius_nonneg n) (radialRadius_lt_one n)).re.measurable
  have hmass : ∀ n, (radialFiniteHerglotzMeasure F hF n : Measure Circle) univ =
      (mu : Measure Circle) univ := by
    intro n
    have hn := congrArg Complex.re (radialHerglotzMeasure_transform hF hre
      (radialRadius_nonneg n) (radialRadius_lt_one n) (mem_ball_self (by norm_num : (0 : ℝ)<1)))
    have hm := congrArg Complex.re (hrep 0 (mem_ball_self (by norm_num : (0 : ℝ)<1)))
    let := isFiniteMeasure_radialHerglotzMeasure hF (radialRadius_nonneg n) (radialRadius_lt_one n)
    simp only [mul_zero, Measure.herglotzTransform_zero, add_re, Complex.ofReal_re,
      mul_re, Complex.ofReal_im, I_re, I_im, mul_one, sub_zero, add_zero] at hn hm
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact hn.symm.trans hm
  apply absolutelyContinuous_of_four_thirds_weak_limit ENNReal.ofReal_ne_top
    (fun n => (continuous_radial_circle hF (radialRadius_nonneg n)
      (radialRadius_lt_one n)).re.measurable.ennreal_ofReal.aemeasurable)
    (fun n => (radial_moment_le_circleAverage hF (radialRadius_nonneg n)
      (radialRadius_lt_one n)).trans (ENNReal.ofReal_le_ofReal
        (hbound _ (radialRadius_nonneg n) (radialRadius_lt_one n))))
    hdensity (tendsto_radialHerglotzMeasure hF hre hrep) hmass

#print axioms continuous_radial_circle
#print axioms circleAverage_comp_real_mul
#print axioms radial_moment_le_circleAverage
#print axioms herglotz_measure_absolutelyContinuous_of_uniform_moment

end Cantor.InverseSpectral.Realization
