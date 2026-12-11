module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.FromGaps
public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.NontangentialImaginary
public import Cantor.InverseSpectral.EndpointProduct.Primitive

/-! # The literal signed interval datum of a divisor

The positive and negative sets retain the actual orientation of every
node-reference interval. Their signed indicator vanishes on the carrier
and is an actual integrable real datum for bounded divisor intervals.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology BigOperators

def divisorPositiveSet (c x : ℕ→ℝ) : Set ℝ := ⋃j,Ioo (c j) (x j)
def divisorNegativeSet (c x : ℕ→ℝ) : Set ℝ := ⋃j,Ioo (x j) (c j)
def divisorPhaseDatum (c x : ℕ→ℝ) (t : ℝ) : ℝ :=
  (divisorPositiveSet c x).indicator (fun _ => 1) t-
    (divisorNegativeSet c x).indicator (fun _ => 1) t

theorem measurable_divisorPhaseDatum (c x : ℕ→ℝ) : Measurable (divisorPhaseDatum c x) :=
  (measurable_const.indicator (MeasurableSet.iUnion (fun _ => measurableSet_Ioo))).sub
    (measurable_const.indicator (MeasurableSet.iUnion (fun _ => measurableSet_Ioo)))

theorem integrable_divisorPhaseDatum {c x : ℕ→ℝ} {A B : ℝ}
    (hc : ∀j,c j∈Icc A B) (hx : ∀j,x j∈Icc A B) :
    Integrable (divisorPhaseDatum c x) volume := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc A B) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hp : divisorPositiveSet c x⊆Icc A B := by
    intro t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    exact ⟨(hc j).1.trans hj.1.le,hj.2.le.trans (hx j).2⟩
  have hn : divisorNegativeSet c x⊆Icc A B := by
    intro t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    exact ⟨(hx j).1.trans hj.1.le,hj.2.le.trans (hc j).2⟩
  exact ((hi.mono_set hp).integrable_indicator (MeasurableSet.iUnion (fun _ => measurableSet_Ioo))).sub
    ((hi.mono_set hn).integrable_indicator (MeasurableSet.iUnion (fun _ => measurableSet_Ioo)))

theorem divisorPhaseDatum_zero_on_carrier {K : Set ℝ} {a b c x : ℕ→ℝ}
    (hgap : ∀j,Disjoint K (Ioo (a j) (b j)))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    {t : ℝ} (ht : t∈K) : divisorPhaseDatum c x t=0 := by
  have hp : t∉divisorPositiveSet c x := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hgap j) ht
      ⟨(hc j).1.trans hj.1,hj.2.trans_le (hx j).2⟩
  have hn : t∉divisorNegativeSet c x := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hgap j) ht
      ⟨(hx j).1.trans_lt hj.1,hj.2.trans (hc j).2⟩
  simp only [divisorPhaseDatum,Set.indicator_of_notMem hp,Set.indicator_of_notMem hn,sub_self]

def divisorPhaseLog (c x : ℕ→ℝ) (z : ℂ) : ℂ :=
  ∫t : ℝ,(divisorPhaseDatum c x t:ℂ)*((t:ℂ)-z)⁻¹

theorem integrable_divisorPhaseLog_integrand {c x : ℕ→ℝ}
    (hi : Integrable (divisorPhaseDatum c x) volume) {z : ℂ} (hz : z.im≠0) :
    Integrable (fun t : ℝ => (divisorPhaseDatum c x t:ℂ)*((t:ℂ)-z)⁻¹) volume := by
  apply hi.ofReal.mul_bdd (continuous_inverse_real_sub_complex hz).aestronglyMeasurable
  filter_upwards with t
  simpa only [Complex.resolvent_real_eq_inv] using Complex.norm_resolvent_real_le z t hz

#print axioms measurable_divisorPhaseDatum
#print axioms integrable_divisorPhaseDatum
#print axioms divisorPhaseDatum_zero_on_carrier
#print axioms integrable_divisorPhaseLog_integrand

end Cantor.InverseSpectral.DirectCauchy
