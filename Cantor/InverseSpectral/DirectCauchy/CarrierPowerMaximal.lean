module

public import Cantor.InverseSpectral.DirectCauchy.CarrierPowerBounds
public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-! # The literal ordinary maximal function of powered carrier data

The zero extension of continuous compact-carrier data is genuinely
bounded, so its ordinary Lebesgue maximal function is finite at every
point. Actual ball averages and the global carrier power integral are
bounded by this literal maximal function, with a fixed radius-four
ball for the global estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal

def carrierPowerMaximal {K : Set ℝ} (f : C(K,ℝ)) (q c : ℝ) : ℝ :=
  ((maximalFunction volume (fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q) c)^(1/q)).toReal

theorem carrierPowerMaximal_nonneg {K : Set ℝ} (f : C(K,ℝ)) (q c : ℝ) :
    0≤carrierPowerMaximal f q c := ENNReal.toReal_nonneg

theorem carrier_power_maximal_lt_top {K : Set ℝ} [CompactSpace K]
    (f : C(K,ℝ)) {q : ℝ} (hq : 0<q) (c : ℝ) :
    maximalFunction volume (fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q) c<⊤ := by
  have hb (t : ℝ) : ENNReal.ofReal (zeroExtendCarrierData f t)^q≤ENNReal.ofReal ‖f‖^q := by
    apply ENNReal.rpow_le_rpow _ hq.le
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (norm_zeroExtendCarrierData_le_norm f t))
  have hcmp := maximalFunction_mono_ae (μ:=volume)
    (f:=fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q)
    (g:=fun _ : ℝ => ENNReal.ofReal ‖f‖^q) (x:=c)
    (Eventually.of_forall (fun t => by simpa only [eNorm_eq_self] using! hb t))
  rw [maximalFunction_const,eNorm_eq_self] at hcmp
  exact hcmp.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top))

theorem carrier_power_ball_average_le_maximal {K : Set ℝ} (hK : IsCompact K)
    (f : C(K,ℝ)) (hf : ∀x,0≤f x) {q c r : ℝ} (hq : 0<q) (hr : 0<r) :
    ((∫t in ball c r,zeroExtendCarrierData f t^q)/(2*r))^(1/q)≤carrierPowerMaximal f q c := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg0 := zeroExtendCarrierData_nonneg hf
  have hi := integrable_power_zeroExtendCarrierData hK f hf hq
  have ht := setLAverage_le_maximalFunction volume
    (fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q) c hr
  simp only [eNorm_eq_self] at ht
  have hpow : (fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q)=
      (fun t => ENNReal.ofReal (zeroExtendCarrierData f t^q)) := by
    funext t
    exact ENNReal.ofReal_rpow_of_nonneg (hg0 t) hq.le
  nth_rw 1 [hpow] at ht
  rw [real_ball_laverage_ofReal hr hi.integrableOn (fun t => Real.rpow_nonneg (hg0 t) q)] at ht
  have hroot := ENNReal.rpow_le_rpow ht (by positivity : 0≤1/q)
  have hfinite := ENNReal.rpow_ne_top_of_nonneg (by positivity : 0≤1/q)
    (carrier_power_maximal_lt_top f hq c).ne
  have hreal := ENNReal.toReal_mono hfinite hroot
  have havg : 0≤(∫t in ball c r,zeroExtendCarrierData f t^q)/(2*r) :=
    div_nonneg (integral_nonneg (fun t => Real.rpow_nonneg (hg0 t) q)) (by positivity)
  simpa only [carrierPowerMaximal,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal havg] using! hreal

theorem carrier_global_power_le_maximal {K : Set ℝ} (hK : IsCompact K) (hK01 : K⊆Icc 0 1)
    (f : C(K,ℝ)) (hf : ∀x,0≤f x) {q c : ℝ} (hq : 0<q) (hc : c∈K) :
    (∫t,zeroExtendCarrierData f t^q)^(1/q)≤8^(1/q)*carrierPowerMaximal f q c := by
  have hg0 := zeroExtendCarrierData_nonneg hf
  have hs : (ball c (4:ℝ)).indicator (fun t => zeroExtendCarrierData f t^q)=
      (fun t => zeroExtendCarrierData f t^q) := by
    funext t
    by_cases ht : t∈ball c (4:ℝ)
    · simp only [indicator_of_mem ht]
    · have hnot : t∉K := by
        intro htK
        have htc := hK01 htK
        have hcc := hK01 hc
        apply ht
        rw [mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [htc.1,hcc.2],by linarith [htc.2,hcc.1]⟩
      simp only [indicator_of_notMem ht,zeroExtendCarrierData,dif_neg hnot,Real.zero_rpow hq.ne']
  have heq : (∫t,zeroExtendCarrierData f t^q)=∫t in ball c (4:ℝ),zeroExtendCarrierData f t^q := by
    rw [←integral_indicator measurableSet_ball,hs]
  have hb := carrier_power_ball_average_le_maximal hK f hf hq (by norm_num : (0:ℝ)<4) (c:=c)
  have hI0 : 0≤∫t in ball c (4:ℝ),zeroExtendCarrierData f t^q :=
    integral_nonneg (fun t => Real.rpow_nonneg (hg0 t) q)
  rw [heq]
  calc
    (∫t in ball c (4:ℝ),zeroExtendCarrierData f t^q)^(1/q)=
        (8:ℝ)^(1/q)*((∫t in ball c (4:ℝ),zeroExtendCarrierData f t^q)/8)^(1/q) := by
      rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤8) (div_nonneg hI0 (by norm_num))]
      congr 1
      ring
    _≤8^(1/q)*carrierPowerMaximal f q c := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤8) _)
      simpa only [show (2:ℝ)*4=8 by norm_num] using! hb

#print axioms carrierPowerMaximal_nonneg
#print axioms carrier_power_maximal_lt_top
#print axioms carrier_power_ball_average_le_maximal
#print axioms carrier_global_power_le_maximal

end Cantor.InverseSpectral.DirectCauchy
