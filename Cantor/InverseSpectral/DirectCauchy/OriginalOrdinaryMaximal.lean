module

public import Cantor.InverseSpectral.DirectCauchy.WeightedCarrierMaximal
public import Cantor.InverseSpectral.DirectCauchy.OriginalVerticalAverage
public import Cantor.InverseSpectral.DirectCauchy.LargeHeightComparison

/-! # Original hypotheses give the actual vertical ordinary-maximal estimate

The genuine original density supplies relative A1 and homogeneous
carrier mass. The proved weighted-to-ordinary maximal comparison feeds
the actual annular summation at small heights. Actual large-height
measure comparison and the fixed radius-four carrier average treat
every remaining height. No analytic maximal estimate is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_vertical_integral_le_ordinary_maximal {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃q C : ℝ,1<q ∧ 0≤C ∧ ∀f : C(compactSpectrum E,ℝ),(∀x,0≤f x) →
      ∀c∈compactSpectrum E,∀y : ℝ,0<y →
        (∫x,f x∂mu ((c:ℂ)+(y:ℂ)*I))≤C*carrierPowerMaximal f q c := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  let eta : ℝ := kap^2/100
  have heta : 0<eta := by dsimp only [eta];positivity
  have hK := isCompact_compactSpectrum hE hmin
  have hK01 := compactSpectrum_subset_unit_interval hmin
  letI : CompactSpace (compactSpectrum E) := isCompact_iff_compactSpace.mp hK
  letI : IsProbabilityMeasure nu := hnu.1
  have hdK : ∀a∈compactSpectrum E,∀r : ℝ,0<r → r≤1 →
      eta*r≤volume.real (compactSpectrum E∩ball a r) := by
    intro a ha r hr hr1
    have ht := compactSpectrum_density hE hmin hkap hkap1 hd ha hr hr1
    have ht' := ENNReal.toReal_mono
      (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne) ht
    rw [ENNReal.toReal_ofReal (by positivity)] at ht'
    simpa only [Real.ball_eq_Ioo,Measure.real] using! ht'
  obtain ⟨_,w,wp,A,hA,hwm,hwi,hw0,hwK,hrepr,hA1,hwp,hwlp⟩ :=
    actual_original_harmonic_measure_density hE hmin hU hk hden nu hnu
  obtain ⟨q,D,hq,hD,hweighted⟩ := relativeA1_weighted_ball_integral_le_ordinary_maximal
    hK hK01 (compactSpectrum_endpoints hmin).1 hwm hwi hw0 hwK hA heta hA1 hdK nu hrepr
  obtain ⟨C0,hC0,hsmall⟩ := actual_original_vertical_integral_le_carrier_averages hE hmin hU hk hden nu hnu mu hmu
  obtain ⟨C1,hC1,hlarge⟩ := actual_original_large_height_test_integral_bound hE hmin hU hk hden nu hnu mu hmu
  have hC10 : 0≤C1 := zero_le_one.trans hC1
  refine ⟨q,(C0+C1)*D,hq,mul_nonneg (add_nonneg hC0 hC10) hD,?_⟩
  intro f hf c hc y hy
  have hM : 0≤carrierPowerMaximal f q c := carrierPowerMaximal_nonneg f q c
  by_cases hy1 : y≤1/128
  · have ht := hsmall c hc y hy hy1 f hf (D*carrierPowerMaximal f q c) (mul_nonneg hD hM)
      (fun r hr => hweighted f hf c hc r hr)
    calc
      (∫x,f x∂mu ((c:ℂ)+(y:ℂ)*I))≤C0*(D*carrierPowerMaximal f q c) := ht
      _≤(C0+C1)*(D*carrierPowerMaximal f q c) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC10) (mul_nonneg hD hM)
      _=((C0+C1)*D)*carrierPowerMaximal f q c := by ring
  · have hfull : (∫x,f x∂nu)≤D*carrierPowerMaximal f q c := by
      have htest := hweighted f hf c hc 4 (by norm_num)
      rw [unit_carrier_map_real_ball_four hK01 nu hc,mul_one] at htest
      apply (continuous_carrier_supported_integral_le hK.isClosed nu f f (fun _ => le_rfl) ?_).trans htest
      intro x hx
      exfalso
      have ht := hK01 x.property
      have hct := hK01 hc
      apply hx
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [ht.1,hct.2],by linarith [ht.2,hct.1]⟩
    calc
      (∫x,f x∂mu ((c:ℂ)+(y:ℂ)*I))≤C1*(∫x,f x∂nu) :=
        hlarge c hc y (le_of_not_ge hy1) f hf
      _≤C1*(D*carrierPowerMaximal f q c) := mul_le_mul_of_nonneg_left hfull hC10
      _≤(C0+C1)*(D*carrierPowerMaximal f q c) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) (mul_nonneg hD hM)
      _=((C0+C1)*D)*carrierPowerMaximal f q c := by ring

#print axioms actual_original_vertical_integral_le_ordinary_maximal

end Cantor.InverseSpectral.DirectCauchy
