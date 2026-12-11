module

public import Cantor.InverseSpectral.DirectCauchy.CarrierPowerMaximal
public import Cantor.InverseSpectral.DirectCauchy.UnitCarrierMassLower

/-! # Actual weighted carrier averages are controlled by an ordinary maximal function

The small-ball estimate uses genuine same-ball reverse Holder and
literal Bochner Holder. Large balls use the same exponent's global
power integral, a proved uniform positive weighted mass, and the fixed
radius-four ordinary maximal estimate. All constants are constructed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal

theorem relativeA1_weighted_ball_integral_le_ordinary_maximal {K : Set ℝ}
    (hK : IsCompact K) (hK01 : K⊆Icc 0 1) (h0 : 0∈K)
    {w : ℝ→ℝ} (hwm : Measurable w) (hwi : Integrable w) (hw0 : ∀t,0≤w t)
    (hzero : ∀t∉K,w t=0) {A kappa : ℝ} (hA : 0<A) (hk : 0<kappa)
    (hA1 : HasRelativeA1Bound K w A)
    (hden : ∀c∈K,∀r : ℝ,0<r → r≤1 → kappa*r≤volume.real (K∩ball c r))
    (nu : Measure K) [IsProbabilityMeasure nu]
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu.map Subtype.val) :
    ∃q D : ℝ,1<q ∧ 0≤D ∧ ∀f : C(K,ℝ),(∀x,0≤f x) →
      ∀c∈K,∀r : ℝ,0<r →
        (∫t in ball c r,zeroExtendCarrierData f t∂nu.map Subtype.val)≤
          (D*carrierPowerMaximal f q c)*(nu.map Subtype.val).real (ball c r) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨p,hp,hwp,C,hC,hRH⟩ :=
    relativeA1_same_ball_gain_with_integrability hK hwm hwi.locallyIntegrable hw0 hzero hA.le hA1 hk hden
  let q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0<p := hpq.pos
  have hq0 : 0<q := hpq.symm.pos
  let D0 : ℝ := C.toReal^(1/p)
  let W : ℝ := (∫t,w t^p)^(1/p)
  let D1 : ℝ := (48*A/kappa)*W*8^(1/q)
  have hD0 : 0≤D0 := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hW : 0≤W := Real.rpow_nonneg (integral_nonneg (fun t => Real.rpow_nonneg (hw0 t) p)) _
  have hD1 : 0≤D1 := by dsimp only [D1];positivity
  have hwMem : MemLp w (ENNReal.ofReal p) := by
    apply (integrable_norm_rpow_iff hwm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hw0 _),ENNReal.toReal_ofReal hp0.le] using! hwp
  have hmass (c r : ℝ) : (nu.map Subtype.val).real (ball c r)=∫t in ball c r,w t := by
    rw [←hrepr,supported_density_real_apply hK.measurableSet hwm hw0 hzero measurableSet_ball,
      ←setIntegral_eq_supported_carrier_inter hK.measurableSet hzero]
  refine ⟨q,D0+D1,hpq.symm.lt,add_nonneg hD0 hD1,?_⟩
  intro f hf c hc r hr
  let g : ℝ→ℝ := zeroExtendCarrierData f
  have hg0 : ∀t,0≤g t := zeroExtendCarrierData_nonneg hf
  have hgm : Measurable g := measurable_zeroExtendCarrierData hK.isClosed f
  have hgp : Integrable (fun t => g t^q) := integrable_power_zeroExtendCarrierData hK f hf hq0
  have hM : 0≤carrierPowerMaximal f q c := carrierPowerMaximal_nonneg f q c
  have hgMem : MemLp g (ENNReal.ofReal q) := by
    apply (integrable_norm_rpow_iff hgm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hg0 _),ENNReal.toReal_ofReal hq0.le] using! hgp
  have hball : (∫t in ball c r,g t∂nu.map Subtype.val)=∫t in ball c r,w t*g t :=
    weighted_real_ball_integral hwm hw0 _ hrepr c r
  rw [hball,hmass]
  by_cases hr1 : r≤1/6
  · have ht := real_weighted_holder_cross hwm hgm hw0 hg0 hpq hr hwi.integrableOn
      hgp.integrableOn (integrableOn_weighted_zeroExtendCarrierData hK.isClosed f hwi.locallyIntegrable c r)
      hC (hRH c hc r hr hr1)
    have hmax := carrier_power_ball_average_le_maximal hK f hf hq0 hr (c:=c)
    calc
      (∫t in ball c r,w t*g t)≤D0*((∫t in ball c r,g t^q)/(2*r))^(1/q)*(∫t in ball c r,w t) := ht
      _≤(D0*carrierPowerMaximal f q c)*(∫t in ball c r,w t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hD0) (integral_nonneg hw0)
      _≤((D0+D1)*carrierPowerMaximal f q c)*(∫t in ball c r,w t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD1) hM) (integral_nonneg hw0)
  · have hprod : Integrable (fun t => w t*g t) :=
      hwi.mul_bdd hgm.aestronglyMeasurable (Eventually.of_forall (norm_zeroExtendCarrierData_le_norm f))
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall hw0) (Eventually.of_forall hg0) hwMem hgMem
    have hmax := carrier_global_power_le_maximal hK hK01 f hf hq0 hc
    have hlarge := relativeA1_unit_large_ball_mass_lower hK.isClosed hK01 h0 hwm hwi.locallyIntegrable
      hw0 hzero hA hk hA1 hden nu hrepr hc (le_of_not_ge hr1)
    rw [hmass] at hlarge
    have hunit : 1≤(48*A/kappa)*(∫t in ball c r,w t) := by
      have heq : (48*A/kappa)*(kappa/(48*A))=1 := by field_simp [hk.ne',hA.ne']
      calc
        (1:ℝ)=(48*A/kappa)*(kappa/(48*A)) := heq.symm
        _≤(48*A/kappa)*(∫t in ball c r,w t) :=
          mul_le_mul_of_nonneg_left hlarge (by positivity)
    have hbase : 0≤W*8^(1/q)*carrierPowerMaximal f q c := by positivity
    calc
      (∫t in ball c r,w t*g t)≤∫t,w t*g t :=
        setIntegral_le_integral hprod (Eventually.of_forall (fun t => mul_nonneg (hw0 t) (hg0 t)))
      _≤W*(∫t,g t^q)^(1/q) := hholder
      _≤W*(8^(1/q)*carrierPowerMaximal f q c) := mul_le_mul_of_nonneg_left hmax hW
      _=W*8^(1/q)*carrierPowerMaximal f q c := by ring
      _≤(W*8^(1/q)*carrierPowerMaximal f q c)*((48*A/kappa)*(∫t in ball c r,w t)) := by
        simpa only [mul_one] using! mul_le_mul_of_nonneg_left hunit hbase
      _=(D1*carrierPowerMaximal f q c)*(∫t in ball c r,w t) := by dsimp only [D1];ring
      _≤((D0+D1)*carrierPowerMaximal f q c)*(∫t in ball c r,w t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD0) hM) (integral_nonneg hw0)

#print axioms relativeA1_weighted_ball_integral_le_ordinary_maximal

end Cantor.InverseSpectral.DirectCauchy
