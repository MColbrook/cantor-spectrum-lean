module

public import Cantor.InverseSpectral.DirectCauchy.CarrierPowerMaximal

/-! # Genuine strong Hardy--Littlewood bound for the powered carrier maximal function

The ordinary maximal function is exactly the canonical Tau Ceti
maximal function. Its strong-type estimate at exponent P/q yields
the literal P-moment bound whenever P>q>0. Restricting the output
integral to the carrier only decreases it.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal

theorem carrierPowerMaximal_moment_le {K : Set ℝ} (hK : IsCompact K)
    (f : C(K,ℝ)) {q P : ℝ} (hq : 0<q) (hP : q<P) :
    (∫⁻c in K,ENNReal.ofReal (carrierPowerMaximal f q c)^P)≤
      maximalFunctionConst 1 (P/q)*(∫⁻t,ENNReal.ofReal (zeroExtendCarrierData f t)^P) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hP0 : 0<P := hq.trans hP
  have hmeas : Measurable (fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q) :=
    (measurable_zeroExtendCarrierData hK.isClosed f).ennreal_ofReal.pow_const q
  have hHL := lintegral_rpow_maximalFunction_le volume
    (f:=fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q)
    (by simpa only [eNorm_eq_self] using! hmeas.aemeasurable) ((one_lt_div hq).2 hP)
  have hvalue (c : ℝ) : ENNReal.ofReal (carrierPowerMaximal f q c)=
      (maximalFunction volume (fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q) c)^(1/q) := by
    exact ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0≤1/q)
      (carrier_power_maximal_lt_top f hq c).ne)
  calc
    (∫⁻c in K,ENNReal.ofReal (carrierPowerMaximal f q c)^P)≤
        ∫⁻c,ENNReal.ofReal (carrierPowerMaximal f q c)^P := by
      simpa only [setLIntegral_univ] using!
        (lintegral_mono_set (f:=fun c => ENNReal.ofReal (carrierPowerMaximal f q c)^P) (μ:=volume) (subset_univ K))
    _=∫⁻c,(maximalFunction volume (fun t => ENNReal.ofReal (zeroExtendCarrierData f t)^q) c)^(P/q) := by
      apply lintegral_congr
      intro c
      rw [hvalue c,←ENNReal.rpow_mul]
      congr 1
      field_simp
    _≤maximalFunctionConst 1 (P/q)*(∫⁻t,ENNReal.ofReal (zeroExtendCarrierData f t)^P) := by
      have hprod : q*(P/q)=P := by field_simp
      simpa only [Module.finrank_self,eNorm_eq_self,←ENNReal.rpow_mul,hprod] using! hHL

#print axioms carrierPowerMaximal_moment_le

end Cantor.InverseSpectral.DirectCauchy
