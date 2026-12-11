module

public import Cantor.InverseSpectral.DirectCauchy.RealWeightedHolder
public import Cantor.InverseSpectral.DirectCauchy.CarrierDataExtension
public import Cantor.InverseSpectral.DirectCauchy.WeightedCarrierMass

/-! # Actual bounded powers and weighted integrals of carrier data

Continuous compact-carrier data have a bounded measurable zero
extension. Their positive powers are genuinely Lebesgue integrable.
The literal withDensity change-of-measure theorem identifies every
weighted ball integral with its actual Bochner product integral.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

theorem norm_zeroExtendCarrierData_le_norm {K : Set ℝ} [CompactSpace K]
    (f : C(K,ℝ)) (t : ℝ) : ‖zeroExtendCarrierData f t‖≤‖f‖ := by
  by_cases ht : t∈K
  · simpa only [zeroExtendCarrierData,dif_pos ht] using! f.norm_coe_le_norm ⟨t,ht⟩
  · simp only [zeroExtendCarrierData,dif_neg ht,norm_zero,norm_nonneg]

theorem integrable_power_zeroExtendCarrierData {K : Set ℝ} (hK : IsCompact K)
    (f : C(K,ℝ)) (hf : ∀x,0≤f x) {q : ℝ} (hq : 0<q) :
    Integrable (fun t => zeroExtendCarrierData f t^q) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hg0 : ∀t,0≤zeroExtendCarrierData f t := zeroExtendCarrierData_nonneg hf
  have hmeas : Measurable (fun t => zeroExtendCarrierData f t^q) :=
    (measurable_zeroExtendCarrierData hK.isClosed f).pow_const q
  have hb (t : ℝ) : ‖zeroExtendCarrierData f t^q‖≤‖f‖^q := by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hg0 t) q)]
    exact Real.rpow_le_rpow (hg0 t)
      ((le_abs_self _).trans (norm_zeroExtendCarrierData_le_norm f t)) hq.le
  have hi : IntegrableOn (fun t => zeroExtendCarrierData f t^q) K :=
    Integrable.of_bound hmeas.aestronglyMeasurable _ (Eventually.of_forall hb)
  have hs : K.indicator (fun t => zeroExtendCarrierData f t^q)=
      (fun t => zeroExtendCarrierData f t^q) := by
    funext t
    by_cases ht : t∈K
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht,zeroExtendCarrierData,dif_neg ht,Real.zero_rpow hq.ne']
  exact hs ▸ (integrable_indicator_iff hK.measurableSet).mpr hi

theorem integrableOn_weighted_zeroExtendCarrierData {K : Set ℝ} [CompactSpace K]
    (hK : IsClosed K) (f : C(K,ℝ)) {w : ℝ→ℝ} (hw : LocallyIntegrable w) (c r : ℝ) :
    IntegrableOn (fun t => w t*zeroExtendCarrierData f t) (ball c r) := by
  have hwi : IntegrableOn w (ball c r) :=
    (hw.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  exact hwi.mul_bdd (measurable_zeroExtendCarrierData hK f).aestronglyMeasurable.restrict
    (Eventually.of_forall (norm_zeroExtendCarrierData_le_norm f))

theorem weighted_real_ball_integral {w g : ℝ→ℝ} (hwm : Measurable w) (hw0 : ∀t,0≤w t)
    (nu : Measure ℝ) (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu)
    (c r : ℝ) : (∫t in ball c r,g t∂nu)=∫t in ball c r,w t*g t := by
  rw [←hrepr,setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hwm.ennreal_ofReal.aemeasurable (Eventually.of_forall (fun t => ENNReal.ofReal_lt_top))
    g measurableSet_ball]
  simp only [ENNReal.toReal_ofReal (hw0 _),smul_eq_mul]

#print axioms norm_zeroExtendCarrierData_le_norm
#print axioms integrable_power_zeroExtendCarrierData
#print axioms integrableOn_weighted_zeroExtendCarrierData
#print axioms weighted_real_ball_integral

end Cantor.InverseSpectral.DirectCauchy
