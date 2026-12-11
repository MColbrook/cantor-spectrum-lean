module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.WeightedMoment

/-! # A literal integrable carrier datum for every finite Cauchy transform

The exact density identity transfers the proved weighted cone moment to
the actual carrier measure. The datum is nonnegative everywhere; its
cone domination holds on one measure-full set, permitting the genuine
cone supremum to be infinite on an exceptional null set.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex MeasureTheory Set TauCeti UpperHalfPlane
open scoped ENNReal

theorem exists_actual_finite_cauchy_cone_datum {K : Set ℝ} (hK : MeasurableSet K)
    (hKsub : K⊆Icc (0:ℝ) 1) (mu : Measure K) {w : ℝ→ℝ} (hwm : Measurable w)
    {p : ℝ} (hp : 1<p) (hwp : MemLp w (ENNReal.ofReal p) volume)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=mu.map Subtype.val)
    (nu : Measure ℝ) [IsFiniteMeasure nu] :
    ∃ (beta : ℝ) (g : K→ℝ),0<beta ∧ beta<1 ∧ (∀t,0≤g t) ∧ Integrable g mu ∧
      ∀ᵐt∂mu,∀z : ℂ,0<z.im → z.im≤2 → |z.re-t.val|≤3*z.im →
        ‖resolventTransform nu z‖^beta≤g t := by
  obtain ⟨beta,hb,hb1,hfin,hint⟩ :=
    exists_weighted_finite_cauchy_cone_moment hK hKsub hwm hp hwp nu
  have hs : ∀ᵐt∂mu.map Subtype.val,t∈K :=
    (ae_map_iff measurable_subtypeVal.aemeasurable hK).mpr
      (Filter.Eventually.of_forall (fun t => t.property))
  rw [hrepr,Measure.restrict_eq_self_of_ae_mem hs] at hfin hint
  have hG := measurable_finiteCauchyConeEnvelope nu beta
  let g : K→ℝ := fun t => (finiteCauchyConeEnvelope nu beta t.val).toReal
  have hgi : Integrable g mu :=
    (integrable_map_measure hG.ennreal_toReal.aestronglyMeasurable
      measurable_subtypeVal.aemeasurable).mp hint
  have hfin' : ∀ᵐt∂mu,finiteCauchyConeEnvelope nu beta t.val<∞ :=
    (ae_map_iff measurable_subtypeVal.aemeasurable
      (measurableSet_lt hG measurable_const)).mp hfin
  refine ⟨beta,g,hb,hb1,(fun t => ENNReal.toReal_nonneg),hgi,?_⟩
  filter_upwards [hfin'] with t ht z hy hheight hcone
  have h := ENNReal.toReal_mono ht.ne
    (cauchy_norm_power_le_finite_cone_envelope nu hb.le hy hheight hcone)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at h
  exact h

#print axioms exists_actual_finite_cauchy_cone_datum

end Cantor.InverseSpectral.DirectCauchy
