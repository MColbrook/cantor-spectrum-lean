module

public import Cantor.InverseSpectral.LocalizedAbsoluteContinuity
public import Cantor.InverseSpectral.Realization.HerglotzAbsoluteContinuity

/-!
# Actual local spectral-measure AC from local radial Hardy bounds

The genuine density measures retain their original common total mass and
weak limit. Hölder control is needed only inside the selected open arc.
The proof reuses the independent inverse-spectral agent's actual radial
Herglotz construction and quantitative Hölder argument, and the coordinator's
proved local finite-measure Portmanteau theorem. No AC conclusion is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Filter MeasureTheory Set
open Cantor.InverseSpectral Cantor.InverseSpectral.Realization
open scoped Topology ENNReal

theorem withDensity_apply_le_four_thirds_local
    {X : Type*} [MeasurableSpace X] {nu : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f nu) {O A : Set X} {C : ℝ≥0∞}
    (hbound : (∫⁻ x in O, (f x)^(4/3:ℝ) ∂nu) ≤ C)
    (hA : MeasurableSet A) (hAO : A ⊆ O) :
    nu.withDensity f A ≤ C^(3/4:ℝ)*(nu A)^(1/4:ℝ) := by
  have hpq : (4/3:ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (nu.restrict A) hpq
    hf.restrict (aemeasurable_const (b := (1:ℝ≥0∞)))
  have hpow : (∫⁻ x in A, (f x)^(4/3:ℝ) ∂nu) ≤ C :=
    (lintegral_mono_set hAO).trans hbound
  rw [withDensity_apply _ hA]
  have h' : (∫⁻ x in A, f x ∂nu) ≤
      (∫⁻ x in A, (f x)^(4/3:ℝ) ∂nu)^(3/4:ℝ)*(nu A)^(1/4:ℝ) := by
    simpa only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,
      Measure.restrict_apply_univ,one_mul,show (1:ℝ)/(4/3)=3/4 by norm_num] using h
  apply h'.trans
  gcongr

theorem uniform_open_of_local_four_thirds_bound
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {nu : Measure X} {O : Set X} {f : ℕ → X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hf : ∀ n, AEMeasurable (f n) nu)
    (hbound : ∀ n, (∫⁻ x in O, (f n x)^(4/3:ℝ) ∂nu) ≤ C) :
    ∀ epsilon : ℝ≥0∞, 0 < epsilon → ∃ delta : ℝ≥0∞, 0 < delta ∧
      ∀ n : ℕ, ∀ U : Set X, IsOpen U → U ⊆ O → nu U < delta →
        nu.withDensity (f n) U ≤ epsilon := by
  intro epsilon hepsilon
  have hcont : Continuous (fun t : ℝ≥0∞ => C^(3/4:ℝ)*t^(1/4:ℝ)) :=
    (ENNReal.continuous_const_mul (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC)).comp
      ENNReal.continuous_rpow_const
  have hzero : C^(3/4:ℝ)*(0:ℝ≥0∞)^(1/4:ℝ)=0 := by simp
  have hevent : ∀ᶠ t : ℝ≥0∞ in 𝓝 0, C^(3/4:ℝ)*t^(1/4:ℝ) < epsilon :=
    hcont.continuousAt.eventually_lt_const (by simpa only [hzero] using hepsilon)
  obtain ⟨delta,hdelta,hsmall⟩ := ENNReal.nhds_zero_basis.eventually_iff.mp hevent
  exact ⟨delta,hdelta,fun n U hU hUO hnuU =>
    (withDensity_apply_le_four_thirds_local (hf n) (hbound n) hU.measurableSet hUO).trans
      (hsmall hnuU).le⟩

theorem restrict_absolutelyContinuous_of_local_four_thirds_weak_limit
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {nu : Measure X} [Measure.OuterRegular nu] {O : Set X} (hO : IsOpen O)
    {mu : FiniteMeasure X} {muN : ℕ → FiniteMeasure X}
    {f : ℕ → X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hf : ∀ n, AEMeasurable (f n) nu)
    (hbound : ∀ n, (∫⁻ x in O, (f n x)^(4/3:ℝ) ∂nu) ≤ C)
    (hdensity : ∀ n, (muN n:Measure X)=nu.withDensity (f n))
    (hlim : Tendsto muN atTop (𝓝 mu))
    (hmass : ∀ n, (muN n:Measure X) univ=(mu:Measure X) univ) :
    (mu:Measure X).restrict O ≪ nu := by
  apply finite_restrict_absolutelyContinuous_of_uniform_open_constant_mass hO hlim hmass
  simpa only [hdensity] using uniform_open_of_local_four_thirds_bound hC hf hbound

/-- A local uniform radial Hardy bound controls the actual representing
measure on the selected open arc, without an artificial global bound. -/
theorem herglotz_measure_restrict_absolutelyContinuous_of_local_moment
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hre : ∀ w ∈ Metric.ball (0:ℂ) 1, 0 ≤ (F w).re)
    {O : Set Circle} (hO : IsOpen O) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ n : ℕ,
      (∫⁻ z : Circle in O, (ENNReal.ofReal ‖F ((radialRadius n:ℂ)*z)‖)^(4/3:ℝ)
        ∂normalizedCircleMeasure) ≤ C)
    {mu : FiniteMeasure Circle}
    (hrep : ∀ w ∈ Metric.ball (0:ℂ) 1,
      F w=(mu:Measure Circle).herglotzTransform w+(F 0).im*Complex.I) :
    (mu:Measure Circle).restrict O ≪ normalizedCircleMeasure := by
  let density (n : ℕ) (z : Circle) := ENNReal.ofReal (F ((radialRadius n:ℂ)*z)).re
  have hdensity : ∀ n, (radialFiniteHerglotzMeasure F hF n:Measure Circle)=
      normalizedCircleMeasure.withDensity (density n) := by
    intro n
    exact circleDensityMeasure_eq_normalized_withDensity _
      (continuous_radial_circle hF (radialRadius_nonneg n) (radialRadius_lt_one n)).re.measurable
  have hmass : ∀ n, (radialFiniteHerglotzMeasure F hF n:Measure Circle) univ=
      (mu:Measure Circle) univ := by
    intro n
    have hn := congrArg Complex.re (radialHerglotzMeasure_transform hF hre
      (radialRadius_nonneg n) (radialRadius_lt_one n)
      (Metric.mem_ball_self (by norm_num : (0:ℝ)<1)))
    have hm := congrArg Complex.re (hrep 0 (Metric.mem_ball_self (by norm_num : (0:ℝ)<1)))
    let := isFiniteMeasure_radialHerglotzMeasure hF (radialRadius_nonneg n) (radialRadius_lt_one n)
    simp only [mul_zero,Measure.herglotzTransform_zero,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,sub_zero,add_zero] at hn hm
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact hn.symm.trans hm
  apply restrict_absolutelyContinuous_of_local_four_thirds_weak_limit hO hC
    (fun n => (continuous_radial_circle hF (radialRadius_nonneg n)
      (radialRadius_lt_one n)).re.measurable.ennreal_ofReal.aemeasurable) ?_
    hdensity (tendsto_radialHerglotzMeasure hF hre hrep) hmass
  intro n
  apply le_trans (b := ∫⁻ z : Circle in O,
    (ENNReal.ofReal ‖F ((radialRadius n:ℂ)*z)‖)^(4/3:ℝ) ∂normalizedCircleMeasure) ?_ (hbound n)
  apply lintegral_mono
  intro z
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)) (by norm_num)

end Cantor.Operators

#print axioms Cantor.Operators.withDensity_apply_le_four_thirds_local
#print axioms Cantor.Operators.uniform_open_of_local_four_thirds_bound
#print axioms Cantor.Operators.restrict_absolutelyContinuous_of_local_four_thirds_weak_limit
#print axioms Cantor.Operators.herglotz_measure_restrict_absolutelyContinuous_of_local_moment
