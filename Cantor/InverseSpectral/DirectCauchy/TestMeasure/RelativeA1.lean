module

public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.CarrierDensity

/-! # The actual carrier density satisfies relative A1

The measurable-set inequality gives a pointwise lower bound on the
Radon--Nikodym density by testing every measurable subset of a ball.
The actual carrier lower density converts its radius factor to the
relative carrier-volume factor, with explicit A1 constant C/kappa.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

theorem relativeA1_of_ball_measure_domination {K : Set ℝ} (hK : MeasurableSet K)
    (mu : Measure ℝ) [IsFiniteMeasure mu] (hmu : ∀ᵐ x ∂mu, x ∈ K)
    {C kappa : ℝ} (hC : 0 < C) (hkappa : 0 < kappa)
    (hden : ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      kappa*r ≤ volume.real (K ∩ ball c r))
    (hdom : HasBallMeasureDomination K mu C) :
    HasRelativeA1Bound K (carrierDensity K mu) (C/kappa) := by
  have hac := absolutelyContinuous_of_ball_measure_domination hK hmu hC hkappa hden hdom
  have hwi := integrable_carrierDensity hK mu
  intro c hc r hr hr1
  let J : Set ℝ := K ∩ ball c r
  have hJ : MeasurableSet J := hK.inter measurableSet_ball
  have hJfin : volume J ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hJfin.lt_top⟩
  have hpoint : ∀ᵐ t ∂volume.restrict J,
      mu.real (ball c r) ≤ C*r*carrierDensity K mu t := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) (hwi.integrableOn.const_mul (C*r))
    intro F hF _
    have hFJ : MeasurableSet (F ∩ J) := hF.inter hJ
    have hFsub : F ∩ J ⊆ ball c r := fun _ hx => hx.2.2
    have ht := hdom c hc r hr hr1 (F ∩ J) hFJ hFsub
    have hKid : K ∩ (F ∩ J) = F ∩ J := by
      ext x
      constructor
      · exact fun hx => hx.2
      · exact fun hx => ⟨hx.2.1, hx⟩
    rw [hKid] at ht
    rw [Measure.restrict_restrict hF, integral_const, smul_eq_mul, integral_const_mul,
      setIntegral_carrierDensity hK mu hmu hac hFJ]
    simpa only [Measure.real, Measure.restrict_apply_univ, mul_comm] using ht
  have hscale : C*r ≤ (C/kappa)*volume.real J := by
    calc
      C*r = (C/kappa)*(kappa*r) := by rw [← mul_assoc, div_mul_cancel₀ C hkappa.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hden c hc r hr hr1) (div_nonneg hC.le hkappa.le)
  filter_upwards [hpoint] with t ht
  rw [setIntegral_carrierDensity hK mu hmu hac hJ]
  calc
    mu.real J ≤ mu.real (ball c r) := measureReal_mono inter_subset_right
    _ ≤ C*r*carrierDensity K mu t := ht
    _ ≤ (C/kappa)*volume.real J*carrierDensity K mu t :=
      mul_le_mul_of_nonneg_right hscale (carrierDensity_nonneg K mu t)

theorem exists_density_relativeA1_of_ball_measure_domination {K : Set ℝ}
    (hK : MeasurableSet K) (mu : Measure ℝ) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ x ∂mu, x ∈ K) {C kappa : ℝ} (hC : 0 < C) (hkappa : 0 < kappa)
    (hden : ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      kappa*r ≤ volume.real (K ∩ ball c r))
    (hdom : HasBallMeasureDomination K mu C) :
    ∃ w : ℝ → ℝ, Measurable w ∧ Integrable w ∧ (∀ t, 0 ≤ w t) ∧
      (∀ t ∉ K, w t = 0) ∧ volume.withDensity (fun t => ENNReal.ofReal (w t)) = mu ∧
      HasRelativeA1Bound K w (C/kappa) := by
  have hac := absolutelyContinuous_of_ball_measure_domination hK hmu hC hkappa hden hdom
  exact ⟨carrierDensity K mu, measurable_carrierDensity hK mu,
    integrable_carrierDensity hK mu, carrierDensity_nonneg K mu,
    fun _ ht => carrierDensity_zero_off mu ht,
    withDensity_carrierDensity hK mu hmu hac,
    relativeA1_of_ball_measure_domination hK mu hmu hC hkappa hden hdom⟩

#print axioms relativeA1_of_ball_measure_domination
#print axioms exists_density_relativeA1_of_ball_measure_domination

end Cantor.InverseSpectral.DirectCauchy
