module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1StrongReverseHolder

/-! # The same actual reverse Holder exponent is globally integrable

The proved same-ball inequality gives a finite power integral on a
neighbourhood of every carrier point. Actual local integrability on
the compact carrier and the zero extension then give global
integrability at precisely that exponent, without selecting a second
unrelated gain.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal NNReal

theorem integrableOn_rpow_of_laverage_finite {w : ℝ→ℝ} {c r p : ℝ}
    (hwm : Measurable w) (hw0 : ∀t,0≤w t) (hp : 0<p)
    (havg : (⨍⁻t in ball c r,ENNReal.ofReal (w t)^p)<⊤) :
    IntegrableOn (fun t => w t^p) (ball c r) := by
  have hball : volume (ball c r)≠⊤ := by rw [Real.volume_ball];exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (volume.restrict (ball c r)) := isFiniteMeasure_restrict.mpr hball
  have hid : volume (ball c r)*(⨍⁻t in ball c r,ENNReal.ofReal (w t)^p)=
      ∫⁻t in ball c r,ENNReal.ofReal (w t)^p := by
    simpa only [Measure.restrict_apply_univ] using!
      measure_mul_laverage (μ:=volume.restrict (ball c r)) (fun t => ENNReal.ofReal (w t)^p)
  have hfinite : (∫⁻t in ball c r,ENNReal.ofReal (w t)^p)<⊤ := by
    rw [←hid]
    exact ENNReal.mul_lt_top hball.lt_top havg
  have hmeas : Measurable (fun t => w t^p) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun t => Real.rpow_nonneg (hw0 t) p))).mpr
  simpa only [ENNReal.ofReal_rpow_of_nonneg (hw0 _) hp.le] using! hfinite

theorem integrable_power_of_compact_same_ball_reverse_holder {K : Set ℝ} {w : ℝ→ℝ}
    (hK : IsCompact K) (hwm : Measurable w) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0) {p : ℝ} (hp : 0<p)
    {C : ℝ≥0∞} (hC : C<⊤)
    (hRH : ∀c∈K,∀r : ℝ,0<r → r≤1/6 →
      (⨍⁻t in ball c r,ENNReal.ofReal (w t)^p)≤
        C*(⨍⁻t in ball c r,ENNReal.ofReal (w t))^p) :
    Integrable (fun t => w t^p) := by
  have hlocal : LocallyIntegrableOn (fun t => w t^p) K := by
    intro c hc
    refine ⟨ball c ((1:ℝ)/12),nhdsWithin_le_nhds (ball_mem_nhds c (by norm_num)),?_⟩
    have hwi : IntegrableOn w (ball c ((1:ℝ)/12)) :=
      (hw.integrableOn_isCompact (isCompact_closedBall c ((1:ℝ)/12))).mono_set ball_subset_closedBall
    have havg : (⨍⁻t in ball c ((1:ℝ)/12),ENNReal.ofReal (w t))<⊤ := by
      rw [real_ball_laverage_ofReal (by norm_num) hwi hw0]
      exact ENNReal.ofReal_lt_top
    apply integrableOn_rpow_of_laverage_finite hwm hw0 hp
    exact (hRH c hc ((1:ℝ)/12) (by norm_num) (by norm_num)).trans_lt
      (ENNReal.mul_lt_top hC (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hp.le havg.ne)))
  have hsupport : K.indicator (fun t => w t^p)=(fun t => w t^p) := by
    funext t
    by_cases ht : t∈K
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht,hzero t ht,Real.zero_rpow hp.ne']
  have hi : Integrable (K.indicator (fun t => w t^p)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hlocal.integrableOn_isCompact hK)
  exact hsupport ▸ hi

theorem relativeA1_same_ball_gain_with_integrability {K : Set ℝ} {w : ℝ→ℝ} {A kappa : ℝ}
    (hK : IsCompact K) (hwm : Measurable w) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0) (hA : 0≤A)
    (hA1 : HasRelativeA1Bound K w A) (hk : 0<kappa)
    (hden : ∀a∈K,∀r : ℝ,0<r → r≤1 → kappa*r≤volume.real (K∩ball a r)) :
    ∃p : ℝ,1<p ∧ Integrable (fun t => w t^p) ∧ ∃C : ℝ≥0∞,C<⊤ ∧
      ∀c∈K,∀r : ℝ,0<r → r≤1/6 →
        (⨍⁻t in ball c r,ENNReal.ofReal (w t)^p)≤
          C*(⨍⁻t in ball c r,ENNReal.ofReal (w t))^p := by
  obtain ⟨p,hp,C,hC,hRH⟩ := relativeA1_same_ball_reverse_holder hK.isClosed hwm hw hw0 hzero hA hA1 hk hden
  exact ⟨p,hp,integrable_power_of_compact_same_ball_reverse_holder hK hwm hw hw0 hzero
    (zero_lt_one.trans hp) hC hRH,C,hC,hRH⟩

#print axioms integrableOn_rpow_of_laverage_finite
#print axioms integrable_power_of_compact_same_ball_reverse_holder
#print axioms relativeA1_same_ball_gain_with_integrability

end Cantor.InverseSpectral.DirectCauchy
