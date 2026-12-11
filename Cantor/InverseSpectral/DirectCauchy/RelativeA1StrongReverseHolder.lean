module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1Gehring
public import Cantor.InverseSpectral.DirectCauchy.RelativeA1MassComparison

/-! # Genuine same-ball reverse Holder improvement on carrier-centred balls

The actual integrated A1 inequality and homogeneous carrier mass give
doubling of the weighted averages. Combining this with the already
proved weak Gehring gain removes the doubled ball on its right side.
The resulting same-ball inequality is the input for ordinary Lebesgue
Holder and Hardy--Littlewood maximal estimates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal NNReal

theorem setIntegral_eq_supported_carrier_inter {K F : Set ℝ} (hK : MeasurableSet K)
    {w : ℝ→ℝ} (hzero : ∀t∉K,w t=0) : (∫t in F,w t)=∫t in K∩F,w t := by
  have hindicator : K.indicator w=w := by
    funext t
    by_cases ht : t∈K
    · exact indicator_of_mem ht w
    · simp only [indicator_of_notMem ht,hzero t ht]
  calc
    (∫t in F,w t)=(∫t in F,K.indicator w t) := by rw [hindicator]
    _=∫t in F∩K,w t := setIntegral_indicator hK
    _=∫t in K∩F,w t := by rw [inter_comm]

private theorem double_average_arithmetic {A kappa r a b : ℝ} (hk : 0<kappa) (hr : 0<r)
    (hcmp : kappa*r*b≤(4*A*r)*a) : b/(4*r)≤(2*A/kappa)*(a/(2*r)) := by
  have hc : b≤4*A*a/kappa := by
    apply (le_div_iff₀ hk).2
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      (b*kappa)*r=kappa*r*b := by ring
      _≤(4*A*r)*a := hcmp
      _=(4*A*a)*r := by ring
  apply (div_le_iff₀ (by positivity : 0<4*r)).2
  calc
    b≤4*A*a/kappa := hc
    _=((2*A/kappa)*(a/(2*r)))*(4*r) := by field_simp [hk.ne',hr.ne']

theorem relativeA1_carrier_laverage_doubling {K : Set ℝ} {w : ℝ→ℝ}
    {A kappa c r : ℝ} (hK : IsClosed K) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0) (hA : 0≤A)
    (hA1 : HasRelativeA1Bound K w A) (hk : 0<kappa) (hc : c∈K)
    (hr : 0<r) (hr1 : 2*r≤1) (hmass : kappa*r≤volume.real (K∩ball c r)) :
    (⨍⁻t in ball c (2*r),ENNReal.ofReal (w t))≤
      ENNReal.ofReal (2*A/kappa)*(⨍⁻t in ball c r,ENNReal.ofReal (w t)) := by
  have hcmp := relativeA1_nested_ball_mass_comparison hK hw hw0 hA hA1 hc
    (by positivity : 0<2*r) hr1 (ball_subset_ball (by linarith : r≤2*r)) hmass
  rw [←setIntegral_eq_supported_carrier_inter hK.measurableSet hzero,
    ←setIntegral_eq_supported_carrier_inter hK.measurableSet hzero] at hcmp
  have hcmp' : kappa*r*(∫t in ball c (2*r),w t)≤(4*A*r)*(∫t in ball c r,w t) := by
    simpa only [show 2*A*(2*r)=4*A*r by ring] using! hcmp
  have hreal := double_average_arithmetic hk hr hcmp'
  have hwi : IntegrableOn w (ball c r) :=
    (hw.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hw2i : IntegrableOn w (ball c (2*r)) :=
    (hw.integrableOn_isCompact (isCompact_closedBall c (2*r))).mono_set ball_subset_closedBall
  rw [real_ball_laverage_ofReal (by positivity : 0<2*r) hw2i hw0,
    real_ball_laverage_ofReal hr hwi hw0]
  simpa only [show 2*(2*r)=4*r by ring,ENNReal.ofReal_mul (show 0≤2*A/kappa by positivity)]
    using! ENNReal.ofReal_le_ofReal hreal

theorem relativeA1_same_ball_reverse_holder {K : Set ℝ} {w : ℝ→ℝ} {A kappa : ℝ}
    (hK : IsClosed K) (hwm : Measurable w) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0) (hA : 0≤A)
    (hA1 : HasRelativeA1Bound K w A) (hk : 0<kappa)
    (hden : ∀a∈K,∀r : ℝ,0<r → r≤1 → kappa*r≤volume.real (K∩ball a r)) :
    ∃p : ℝ,1<p ∧ ∃C : ℝ≥0∞,C<⊤ ∧ ∀c∈K,∀r : ℝ,0<r → r≤1/6 →
      (⨍⁻t in ball c r,ENNReal.ofReal (w t)^p)≤
        C*(⨍⁻t in ball c r,ENNReal.ofReal (w t))^p := by
  obtain ⟨epsilon,hepsilon,C,hgain⟩ :=
    relativeA1_gehring_gain hK hwm hw hw0 hzero hA hA1 hk hden
  let p : ℝ := 1+epsilon
  have hp : 0<p := by dsimp only [p];linarith
  let D : ℝ≥0∞ := ENNReal.ofReal (2*A/kappa)
  refine ⟨p,by dsimp only [p];linarith,(C:ℝ≥0∞)*D^p,?_,?_⟩
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))
  intro c hc r hr hr1
  have ht := hgain c (2*r) (by positivity) (by linarith)
  have hd := relativeA1_carrier_laverage_doubling hK hw hw0 hzero hA hA1 hk hc hr
    (by linarith : 2*r≤1) (hden c hc r hr (by linarith))
  have hpower := ENNReal.rpow_le_rpow hd hp.le
  calc
    (⨍⁻t in ball c r,ENNReal.ofReal (w t)^p)≤
        C*(⨍⁻t in ball c (2*r),ENNReal.ofReal (w t))^p := by
      simpa only [show (2*r)/2=r by ring] using! ht
    _≤C*(D*(⨍⁻t in ball c r,ENNReal.ofReal (w t)))^p :=
      mul_le_mul le_rfl hpower zero_le zero_le
    _=((C:ℝ≥0∞)*D^p)*(⨍⁻t in ball c r,ENNReal.ofReal (w t))^p := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,mul_assoc]

#print axioms setIntegral_eq_supported_carrier_inter
#print axioms relativeA1_carrier_laverage_doubling
#print axioms relativeA1_same_ball_reverse_holder

end Cantor.InverseSpectral.DirectCauchy
