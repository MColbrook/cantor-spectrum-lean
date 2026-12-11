module

public import Cantor.InverseSpectral.Realization.WeakAbsoluteContinuity
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniform absolute continuity from the actual 4/3 moment bound

Hölder's inequality is Mathlib's kernel-checked ENNReal integral inequality.
The weak-limit conclusion uses the explicit finite-measure Portmanteau bridge,
including measures of mass zero.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Quantitative Hölder control on every measurable set, with exact conjugate
exponents 4/3 and 4. -/
theorem withDensity_apply_le_four_thirds
    {X : Type*} [MeasurableSpace X] {nu : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f nu) {C : ℝ≥0∞}
    (hbound : (∫⁻ x, (f x)^(4/3 : ℝ) ∂nu)≤C)
    {A : Set X} (hA : MeasurableSet A) :
    nu.withDensity f A ≤ C^(3/4 : ℝ)*(nu A)^(1/4 : ℝ) := by
  have hpq : (4/3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (nu.restrict A) hpq
    hf.restrict (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hpow : (∫⁻ x in A, (f x)^(4/3 : ℝ) ∂nu)≤C :=
    (setLIntegral_le_lintegral A _).trans hbound
  rw [withDensity_apply _ hA]
  have h' : (∫⁻ x in A, f x ∂nu) ≤
      (∫⁻ x in A, (f x)^(4/3 : ℝ) ∂nu)^(3/4 : ℝ)*(nu A)^(1/4 : ℝ) := by
    simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, one_mul, show (1 : ℝ)/(4/3)=3/4 by norm_num] using h
  apply h'.trans
  gcongr

/-- A fixed finite 4/3 moment bound gives uniform absolute continuity of the
corresponding density measures. -/
theorem uniform_open_of_four_thirds_bound
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {nu : Measure X} {f : ℕ → X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C≠∞)
    (hf : ∀ n, AEMeasurable (f n) nu)
    (hbound : ∀ n, (∫⁻ x, (f n x)^(4/3 : ℝ) ∂nu)≤C) :
    ∀ epsilon : ℝ≥0∞, 0<epsilon → ∃ delta : ℝ≥0∞, 0<delta ∧
      ∀ n : ℕ, ∀ U : Set X, IsOpen U → nu U<delta → nu.withDensity (f n) U ≤ epsilon := by
  intro epsilon hepsilon
  have hcont : Continuous (fun t : ℝ≥0∞ => C^(3/4 : ℝ)*t^(1/4 : ℝ)) :=
    (ENNReal.continuous_const_mul (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC)).comp
      ENNReal.continuous_rpow_const
  have hzero : C^(3/4 : ℝ)*(0 : ℝ≥0∞)^(1/4 : ℝ)=0 := by simp
  have hevent : ∀ᶠ t : ℝ≥0∞ in 𝓝 0, C^(3/4 : ℝ)*t^(1/4 : ℝ)<epsilon :=
    (hcont.continuousAt.eventually_lt_const (by simpa only [hzero] using hepsilon))
  obtain ⟨delta,hdelta,hsmall⟩ := ENNReal.nhds_zero_basis.eventually_iff.mp hevent
  exact ⟨delta,hdelta,fun n U hU hnuU =>
    (withDensity_apply_le_four_thirds (hf n) (hbound n) hU.measurableSet).trans
      (hsmall hnuU).le⟩

/-- A genuine weak limit of density measures with a uniform finite 4/3 moment
bound and constant mass is absolutely continuous. -/
theorem absolutelyContinuous_of_four_thirds_weak_limit
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {nu : Measure X} [Measure.OuterRegular nu]
    {mu : FiniteMeasure X} {muN : ℕ → FiniteMeasure X}
    {f : ℕ → X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C≠∞)
    (hf : ∀ n, AEMeasurable (f n) nu)
    (hbound : ∀ n, (∫⁻ x, (f n x)^(4/3 : ℝ) ∂nu)≤C)
    (hdensity : ∀ n, (muN n : Measure X)=nu.withDensity (f n))
    (hlim : Tendsto muN atTop (𝓝 mu))
    (hmass : ∀ n, (muN n : Measure X) univ = (mu : Measure X) univ) :
    (mu : Measure X) ≪ nu := by
  apply finite_absolutelyContinuous_of_tendsto_uniform_open_constant_mass hlim hmass
  simpa only [hdensity] using uniform_open_of_four_thirds_bound hC hf hbound

#print axioms withDensity_apply_le_four_thirds
#print axioms uniform_open_of_four_thirds_bound
#print axioms absolutelyContinuous_of_four_thirds_weak_limit

end Cantor.InverseSpectral.Realization
