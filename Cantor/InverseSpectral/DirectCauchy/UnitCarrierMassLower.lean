module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1AllRadii
public import Cantor.InverseSpectral.DirectCauchy.CarrierDataExtension

/-! # Actual large carrier balls have a uniform positive weighted mass

The unit-carrier normalization makes every radius-four ball centred
on the carrier have actual probability mass one. The proved all-radii
relative A1 comparison and radius-one-sixth homogeneous carrier mass
therefore give a common lower bound for every larger ball. No unknown
weighted denominator is assumed positive.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set

theorem unit_carrier_map_real_ball_four {K : Set ℝ} (hK01 : K⊆Icc 0 1)
    (nu : Measure K) [IsProbabilityMeasure nu] {c : ℝ} (hc : c∈K) :
    (nu.map Subtype.val).real (ball c 4)=1 := by
  have hpre : Subtype.val ⁻¹' ball c 4=(univ : Set K) := by
    ext x
    simp only [mem_preimage,mem_univ,iff_true]
    have ht := hK01 x.property
    have hct := hK01 hc
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1,hct.2],by linarith [ht.2,hct.1]⟩
  rw [Measure.real,Measure.map_apply measurable_subtypeVal measurableSet_ball,hpre,measure_univ]
  norm_num

theorem relativeA1_unit_large_ball_mass_lower {K : Set ℝ} (hK : IsClosed K)
    (hK01 : K⊆Icc 0 1) (h0 : 0∈K)
    {w : ℝ→ℝ} (hwm : Measurable w) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0)
    {A kappa : ℝ} (hA : 0<A) (hk : 0<kappa) (hA1 : HasRelativeA1Bound K w A)
    (hden : ∀c∈K,∀r : ℝ,0<r → r≤1 → kappa*r≤volume.real (K∩ball c r))
    (nu : Measure K) [IsProbabilityMeasure nu]
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu.map Subtype.val)
    {c R : ℝ} (hc : c∈K) (hR : (1:ℝ)/6≤R) :
    kappa/(48*A)≤(nu.map Subtype.val).real (ball c R) := by
  have hcmp := relativeA1_unit_weighted_carrier_mass_comparison hK hK01 h0 hwm hw hw0 hzero hA.le hA1
    hc (by norm_num : (0:ℝ)<4) (ball_subset_ball (by norm_num : (1:ℝ)/6≤4))
    (hden c hc ((1:ℝ)/6) (by norm_num) (by norm_num))
  rw [hrepr,unit_carrier_map_real_ball_four hK01 nu hc] at hcmp
  have hsmall : kappa/(48*A)≤(nu.map Subtype.val).real (ball c ((1:ℝ)/6)) := by
    apply (div_le_iff₀ (by positivity : 0<48*A)).2
    nlinarith [hcmp]
  exact hsmall.trans (measureReal_mono (ball_subset_ball hR))

#print axioms unit_carrier_map_real_ball_four
#print axioms relativeA1_unit_large_ball_mass_lower

end Cantor.InverseSpectral.DirectCauchy
