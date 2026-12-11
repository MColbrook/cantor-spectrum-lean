module

public import Cantor.InverseSpectral.DirectCauchy.WeightedCarrierMass
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The literal relative A1 inequality at every radius on a unit carrier

For a carrier in [0,1], every carrier-centred ball of radius at least
one contains the carrier up to a Lebesgue-null sphere. The already
proved radius-one inequality at zero therefore gives the same relative
A1 inequality at all larger radii. This concerns carrier-restricted
averages; no whole-line A1 property of a zero extension is asserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set

theorem unit_carrier_restrict_large_ball {K : Set ℝ} (hK01 : K⊆Icc 0 1)
    {x r : ℝ} (hx : x∈K) (hr : 1≤r) :
    volume.restrict (K∩ball x r)=volume.restrict K := by
  have hae : ∀ᵐt∂(volume:Measure ℝ),t∉sphere x r := by
    rw [ae_iff]
    simpa only [not_not] using! (Measure.addHaar_sphere volume x r)
  apply Measure.restrict_congr_set
  filter_upwards [hae] with t ht
  constructor
  · intro htK
    exact htK.1
  · intro htK
    refine ⟨htK,?_⟩
    have htI := hK01 htK
    have hxI := hK01 hx
    have hdist : dist t x≤r := by
      rw [Real.dist_eq]
      have hunit : |t-x|≤1 := abs_le.mpr ⟨by linarith [htI.1,hxI.2],by linarith [htI.2,hxI.1]⟩
      exact hunit.trans hr
    have hneq : dist t x≠r := by simpa only [mem_sphere] using! ht
    exact mem_ball.mpr (lt_of_le_of_ne hdist hneq)

theorem relativeA1_unit_carrier_all_radii {K : Set ℝ} (hK01 : K⊆Icc 0 1) (h0 : 0∈K)
    {w : ℝ→ℝ} {A : ℝ} (hA1 : HasRelativeA1Bound K w A) :
    ∀a∈K,∀r : ℝ,0<r → ∀ᵐt∂(volume.restrict (K∩ball a r)),
      (∫x in K∩ball a r,w x)≤A*volume.real (K∩ball a r)*w t := by
  intro a ha r hr
  by_cases hr1 : r≤1
  · exact hA1 a ha r hr hr1
  have hlarge : 1≤r := (lt_of_not_ge hr1).le
  have hbase := hA1 0 h0 1 (by norm_num) le_rfl
  have hsbase := unit_carrier_restrict_large_ball hK01 h0 (le_refl (1:ℝ))
  have hsnew := unit_carrier_restrict_large_ball hK01 ha hlarge
  have hmbase : volume.real (K∩ball 0 1)=volume.real K := by
    simpa only [measureReal_restrict_apply MeasurableSet.univ,univ_inter] using!
      congrArg (fun mu : Measure ℝ => mu.real univ) hsbase
  have hmnew : volume.real (K∩ball a r)=volume.real K := by
    simpa only [measureReal_restrict_apply MeasurableSet.univ,univ_inter] using!
      congrArg (fun mu : Measure ℝ => mu.real univ) hsnew
  rw [hsbase,hmbase] at hbase
  rw [hsnew,hmnew]
  exact hbase

theorem relativeA1_unit_carrier_nested_mass_comparison {K : Set ℝ}
    (hK01 : K⊆Icc 0 1) (h0 : 0∈K) {w : ℝ→ℝ} {A kappa x a R r : ℝ}
    (hw : LocallyIntegrable w) (hw0 : ∀t,0≤w t) (hA : 0≤A)
    (hA1 : HasRelativeA1Bound K w A) (hx : x∈K) (hR : 0<R)
    (hsub : ball a r⊆ball x R) (hmass : kappa*r≤volume.real (K∩ball a r)) :
    kappa*r*(∫t in K∩ball x R,w t)≤(2*A*R)*(∫t in K∩ball a r,w t) := by
  letI : IsFiniteMeasure (volume.restrict (K∩ball a r)) := isFiniteMeasure_restrict.mpr
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
  have hsmall : IntegrableOn w (K∩ball a r) :=
    (hw.integrableOn_isCompact (isCompact_closedBall a r)).mono_set
      (fun t ht => ball_subset_closedBall ht.2)
  have hpoint := ae_restrict_of_ae_restrict_of_subset
    (show K∩ball a r⊆K∩ball x R from fun t ht => ⟨ht.1,hsub ht.2⟩)
    (relativeA1_unit_carrier_all_radii hK01 h0 hA1 x hx R hR)
  have hint := integral_mono_ae (integrable_const (∫t in K∩ball x R,w t))
    (hsmall.const_mul (A*volume.real (K∩ball x R))) hpoint
  simp only [integral_const,smul_eq_mul,integral_const_mul,
    measureReal_restrict_apply MeasurableSet.univ,univ_inter] at hint
  have hlarge0 : 0≤∫t in K∩ball x R,w t := integral_nonneg hw0
  have hsmall0 : 0≤∫t in K∩ball a r,w t := integral_nonneg hw0
  have hvolume : volume.real (K∩ball x R)≤2*R := by
    have h := measureReal_mono (μ:=volume) (s₁:=K∩ball x R) (s₂:=ball x R) inter_subset_right
    simpa only [Real.volume_real_ball hR.le] using! h
  calc
    kappa*r*(∫t in K∩ball x R,w t)≤volume.real (K∩ball a r)*(∫t in K∩ball x R,w t) :=
      mul_le_mul_of_nonneg_right hmass hlarge0
    _≤(A*volume.real (K∩ball x R))*(∫t in K∩ball a r,w t) := hint
    _≤(A*(2*R))*(∫t in K∩ball a r,w t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvolume hA) hsmall0
    _=(2*A*R)*(∫t in K∩ball a r,w t) := by ring

theorem relativeA1_unit_weighted_carrier_mass_comparison {K : Set ℝ}
    (hK : IsClosed K) (hK01 : K⊆Icc 0 1) (h0 : 0∈K)
    {w : ℝ→ℝ} {A kappa x a R r : ℝ} (hwm : Measurable w) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hx : x∈K) (hR : 0<R) (hsub : ball a r⊆ball x R)
    (hmass : kappa*r≤volume.real (K∩ball a r)) :
    kappa*r*(volume.withDensity (fun t => ENNReal.ofReal (w t))).real (ball x R)≤
      (2*A*R)*(volume.withDensity (fun t => ENNReal.ofReal (w t))).real (ball a r) := by
  rw [supported_density_real_apply hK.measurableSet hwm hw0 hzero measurableSet_ball,
    supported_density_real_apply hK.measurableSet hwm hw0 hzero measurableSet_ball]
  exact relativeA1_unit_carrier_nested_mass_comparison hK01 h0 hw hw0 hA hA1 hx hR hsub hmass

#print axioms unit_carrier_restrict_large_ball
#print axioms relativeA1_unit_carrier_all_radii
#print axioms relativeA1_unit_carrier_nested_mass_comparison
#print axioms relativeA1_unit_weighted_carrier_mass_comparison

end Cantor.InverseSpectral.DirectCauchy
