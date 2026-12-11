module

public import Cantor.InverseSpectral.DirectCauchy.CarrierDataExtension

/-! # Carrier-supported tests are bounded by literal real-ball averages

The zero extension and the genuine map integral theorem convert the
carrier integral to the real-line integral. A nonnegative continuous
test bounded by f and vanishing outside a real ball therefore obeys
the actual average bound for f on that ball.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set

theorem continuous_carrier_supported_integral_le {K : Set ℝ} [CompactSpace K]
    (hK : IsClosed K) (nu : Measure K) [IsFiniteMeasure nu]
    (f g : C(K,ℝ)) (hgf : ∀x,g x≤f x) {c R : ℝ}
    (hgs : ∀x : K,x.val∉ball c R → g x=0) :
    (∫x,g x∂nu)≤∫t in ball c R,zeroExtendCarrierData f t∂nu.map Subtype.val := by
  have hg : Integrable g nu := by
    simpa using! g.continuous.continuousOn.integrableOn_compact (μ:=nu) isCompact_univ
  have hfmap := integrable_zeroExtendCarrierData_map hK nu f
  have hmap := hfmap.indicator (s:=ball c R) measurableSet_ball
  have hcomp := (integrable_map_measure
    ((measurable_zeroExtendCarrierData hK f).indicator (s:=ball c R) measurableSet_ball).aestronglyMeasurable
    measurable_subtypeVal.aemeasurable).1 hmap
  rw [←integral_indicator measurableSet_ball,
    integral_map measurable_subtypeVal.aemeasurable
      ((measurable_zeroExtendCarrierData hK f).indicator (s:=ball c R) measurableSet_ball).aestronglyMeasurable]
  apply integral_mono hg hcomp
  intro x
  by_cases hx : x.val∈ball c R
  · simpa only [Function.comp_def,indicator_of_mem hx,zeroExtendCarrierData,dif_pos x.property] using! hgf x
  · simp only [Function.comp_def,indicator_of_notMem hx,hgs x hx,le_refl]

theorem finite_geometric_sum_le {q : ℝ} (hq0 : 0≤q) (hq1 : q<1) (N : ℕ) :
    (∑j∈Finset.range N,q^j)≤1/(1-q) := by
  have hid : (∑j∈Finset.range N,q^j)*(1-q)=1-q^N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,pow_succ]
      nlinarith
  apply (le_div_iff₀ (sub_pos.mpr hq1)).2
  rw [hid]
  linarith [pow_nonneg hq0 N]

#print axioms continuous_carrier_supported_integral_le
#print axioms finite_geometric_sum_le

end Cantor.InverseSpectral.DirectCauchy
