module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1Gehring

/-! # Actual higher integrability of a compact relative A1 weight

The genuine Gehring estimate has finite right-hand side because the
original weight is locally integrable. Finite extended power integrals
give literal Bochner integrability on each half-ball. Compactness of the
carrier and the proved zero extension then give global integrability of
an actual power strictly larger than one.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal NNReal

theorem integrableOn_rpow_of_laverage_bound {w : ℝ→ℝ} {x0 R epsilon : ℝ} {C : ℝ≥0}
    (hwm : Measurable w) (hw0 : ∀t,0≤w t) (hwi : IntegrableOn w (ball x0 R))
    (hR : 0<R) (hepsilon : 0<epsilon)
    (hbound : (⨍⁻x in ball x0 (R/2),ENNReal.ofReal (w x)^(1+epsilon))≤
      C*(⨍⁻x in ball x0 R,ENNReal.ofReal (w x))^(1+epsilon)) :
    IntegrableOn (fun x => w x^(1+epsilon)) (ball x0 (R/2)) := by
  have hp : 0<1+epsilon := by linarith
  have houter : (∫⁻x in ball x0 R,ENNReal.ofReal (w x))<⊤ := by
    rw [←ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hw0)]
    exact ENNReal.ofReal_lt_top
  have houterAvg := setLAverage_lt_top houter.ne
  have hrhs : (C:ℝ≥0∞)*(⨍⁻x in ball x0 R,ENNReal.ofReal (w x))^(1+epsilon)<⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hp.le houterAvg.ne))
  have hhalfAvg := hbound.trans_lt hrhs
  have hhalfMeasure : volume (ball x0 (R/2))≠⊤ := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (volume.restrict (ball x0 (R/2))) :=
    isFiniteMeasure_restrict.mpr hhalfMeasure
  have hidentity : volume (ball x0 (R/2))*
      (⨍⁻x in ball x0 (R/2),ENNReal.ofReal (w x)^(1+epsilon))=
      ∫⁻x in ball x0 (R/2),ENNReal.ofReal (w x)^(1+epsilon) := by
    simpa only [Measure.restrict_apply_univ] using!
      measure_mul_laverage (μ:=volume.restrict (ball x0 (R/2)))
        (fun x => ENNReal.ofReal (w x)^(1+epsilon))
  have hfinite : (∫⁻x in ball x0 (R/2),ENNReal.ofReal (w x)^(1+epsilon))<⊤ := by
    rw [←hidentity]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hhalfMeasure) hhalfAvg
  have hpower : ∀x,ENNReal.ofReal (w x^(1+epsilon))=ENNReal.ofReal (w x)^(1+epsilon) :=
    fun x => (ENNReal.ofReal_rpow_of_nonneg (hw0 x) hp.le).symm
  have hmeas : Measurable (fun x => w x^(1+epsilon)) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => Real.rpow_nonneg (hw0 x) _))).mpr
  simpa only [hpower] using! hfinite

theorem relativeA1_actual_higher_integrability {K : Set ℝ} {w : ℝ→ℝ} {A kappa : ℝ}
    (hK : IsCompact K) (hwm : Measurable w) (hw : LocallyIntegrable w) (hw0 : ∀t,0≤w t)
    (hzero : ∀t∉K,w t=0) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hk : 0<kappa)
    (hden : ∀a∈K,∀rho : ℝ,0<rho → rho≤1 →
      kappa*rho≤volume.real (K∩ball a rho)) :
    ∃p : ℝ,1<p ∧ Integrable (fun x => w x^p) := by
  obtain ⟨epsilon,hepsilon,C,hgain⟩ :=
    relativeA1_gehring_gain hK.isClosed hwm hw hw0 hzero hA hA1 hk hden
  have hp : 0<1+epsilon := by linarith
  have hlocal : LocallyIntegrable (fun x => w x^(1+epsilon)) := by
    intro x
    refine ⟨ball x ((1:ℝ)/6),ball_mem_nhds x (by norm_num),?_⟩
    have hwi : IntegrableOn w (ball x ((1:ℝ)/3)) :=
      (hw.integrableOn_isCompact (isCompact_closedBall x ((1:ℝ)/3))).mono_set ball_subset_closedBall
    have hpower := integrableOn_rpow_of_laverage_bound hwm hw0 hwi (by norm_num) hepsilon
      (hgain x ((1:ℝ)/3) (by norm_num) le_rfl)
    simpa only [show ((1:ℝ)/3)/2=1/6 by norm_num] using! hpower
  have hsupport : K.indicator (fun x => w x^(1+epsilon))=(fun x => w x^(1+epsilon)) := by
    funext x
    by_cases hx : x∈K
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,hzero x hx,Real.zero_rpow hp.ne']
  have hi : Integrable (K.indicator (fun x => w x^(1+epsilon))) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hlocal.integrableOn_isCompact hK)
  exact ⟨1+epsilon,by linarith,hsupport ▸ hi⟩

theorem relativeA1_actual_memLp_gain {K : Set ℝ} {w : ℝ→ℝ} {A kappa : ℝ}
    (hK : IsCompact K) (hwm : Measurable w) (hw : LocallyIntegrable w) (hw0 : ∀t,0≤w t)
    (hzero : ∀t∉K,w t=0) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hk : 0<kappa)
    (hden : ∀a∈K,∀rho : ℝ,0<rho → rho≤1 →
      kappa*rho≤volume.real (K∩ball a rho)) :
    ∃p : ℝ,1<p ∧ MemLp w (ENNReal.ofReal p) := by
  obtain ⟨p,hp,hint⟩ := relativeA1_actual_higher_integrability hK hwm hw hw0 hzero hA hA1 hk hden
  have hp0 : 0<p := lt_trans (by norm_num) hp
  have hnorm : Integrable (fun x => ‖w x‖^(ENNReal.ofReal p).toReal) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hw0 _),ENNReal.toReal_ofReal hp0.le] using! hint
  exact ⟨p,hp,(integrable_norm_rpow_iff hwm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp hnorm⟩

#print axioms integrableOn_rpow_of_laverage_bound
#print axioms relativeA1_actual_higher_integrability
#print axioms relativeA1_actual_memLp_gain

end Cantor.InverseSpectral.DirectCauchy
