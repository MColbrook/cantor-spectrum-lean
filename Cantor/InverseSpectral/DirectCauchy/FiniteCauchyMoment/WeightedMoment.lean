module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.QuarterMoment
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-! # The actual finite Cauchy cone envelope is integrable against an Lp density

The exponent is chosen from the actual Holder conjugate of the density
exponent. No L2 density or absolute continuity of the Cauchy measure is
assumed. The literal cone envelope may be infinite on a null set.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology ENNReal

def finiteCauchyConeEnvelope (nu : Measure ℝ) (beta : ℝ) (t : ℝ) : ℝ≥0∞ :=
  (nontangentialMaximalFunction 4 3 (resolventTransform nu) t)^beta

theorem measurable_finiteCauchyConeEnvelope (nu : Measure ℝ) (beta : ℝ) :
    Measurable (finiteCauchyConeEnvelope nu beta) :=
  (measurable_actual_nontangential_maximum 4 3 (resolventTransform nu)).pow_const beta

theorem exists_weighted_finite_cauchy_cone_integral {K : Set ℝ} (hK : MeasurableSet K)
    (hKsub : K⊆Icc (0:ℝ) 1) {w : ℝ→ℝ} (hwm : Measurable w)
    {p : ℝ} (hp : 1<p) (hwp : MemLp w (ENNReal.ofReal p) volume)
    (nu : Measure ℝ) [IsFiniteMeasure nu] :
    ∃beta : ℝ,0<beta ∧ beta<1 ∧
      (∫⁻t in K,finiteCauchyConeEnvelope nu beta t
        ∂volume.withDensity (fun t => ENNReal.ofReal (w t)))<∞ := by
  let q : ℝ := p/(p-1)
  have hp0 : 0<p := zero_lt_one.trans hp
  have hq1 : 1<q := by
    dsimp [q]
    exact (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq : 0<q := zero_lt_one.trans hq1
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let beta : ℝ := 1/(4*q)
  have hb : 0<beta := by dsimp [beta];positivity
  have hb1 : beta<1 := by
    dsimp [beta]
    exact (div_lt_one (by positivity : 0<4*q)).mpr (by linarith)
  have hbq : beta*q=1/4 := by
    dsimp [beta]
    field_simp [hq.ne']
    <;> ring
  let m : Measure ℝ := volume.restrict K
  have hwpK : MemLp w (ENNReal.ofReal p) m := hwp.mono_measure Measure.restrict_le_self
  have hW : (∫⁻t,‖w t‖ₑ^p∂m)<∞ :=
    lt_top_iff_ne_top.mpr (hwpK.lintegral_enorm_rpow_ne_top hp0)
  have hG : Measurable (finiteCauchyConeEnvelope nu beta) :=
    measurable_finiteCauchyConeEnvelope nu beta
  have hGq : (∫⁻t,(finiteCauchyConeEnvelope nu beta t)^q∂m)<∞ := by
    change (∫⁻t in K,((nontangentialMaximalFunction 4 3 (resolventTransform nu) t)^beta)^q)<∞
    simp_rw [←ENNReal.rpow_mul,hbq]
    have hsub : K⊆Icc (-1:ℝ) 1 := by
      intro t ht
      exact ⟨by linarith [(hKsub ht).1],(hKsub ht).2⟩
    have hm : (∫⁻t in K,(nontangentialMaximalFunction 4 3 (resolventTransform nu) t)^(1/4:ℝ))≤
        ∫⁻t in Icc (-1:ℝ) 1,(nontangentialMaximalFunction 4 3 (resolventTransform nu) t)^(1/4:ℝ) :=
      lintegral_mono_set hsub
    exact hm.trans_lt (finite_cauchy_quarter_cone_moment nu)
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq m hpq hwpK.aestronglyMeasurable.enorm
    hG.aemeasurable
  have hFin : (∫⁻t,‖w t‖ₑ^p∂m)^(1/p)*
      (∫⁻t,(finiteCauchyConeEnvelope nu beta t)^q∂m)^(1/q)<∞ :=
    ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hW.ne))
      (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hGq.ne))
  refine ⟨beta,hb,hb1,?_⟩
  rw [restrict_withDensity hK,lintegral_withDensity_eq_lintegral_mul₀
    hwm.ennreal_ofReal.aemeasurable.restrict hG.aemeasurable]
  change (∫⁻t,ENNReal.ofReal (w t)*finiteCauchyConeEnvelope nu beta t∂m)<∞
  apply (lintegral_mono (fun t =>
    mul_le_mul (Real.ofReal_le_eNorm (w t)) le_rfl zero_le zero_le)).trans_lt
  exact hHolder.trans_lt hFin

theorem exists_weighted_finite_cauchy_cone_moment {K : Set ℝ} (hK : MeasurableSet K)
    (hKsub : K⊆Icc (0:ℝ) 1) {w : ℝ→ℝ} (hwm : Measurable w)
    {p : ℝ} (hp : 1<p) (hwp : MemLp w (ENNReal.ofReal p) volume)
    (nu : Measure ℝ) [IsFiniteMeasure nu] :
    ∃beta : ℝ,0<beta ∧ beta<1 ∧
      (∀ᵐt∂(volume.withDensity (fun t => ENNReal.ofReal (w t))).restrict K,
        finiteCauchyConeEnvelope nu beta t<∞) ∧
      Integrable (fun t => (finiteCauchyConeEnvelope nu beta t).toReal)
        ((volume.withDensity (fun t => ENNReal.ofReal (w t))).restrict K) := by
  obtain ⟨beta,hb,hb1,hi⟩ := exists_weighted_finite_cauchy_cone_integral hK hKsub hwm hp hwp nu
  have hG := measurable_finiteCauchyConeEnvelope nu beta
  exact ⟨beta,hb,hb1,ae_lt_top hG hi.ne,integrable_toReal_of_lintegral_ne_top hG.aemeasurable hi.ne⟩

theorem cauchy_norm_power_le_finite_cone_envelope (nu : Measure ℝ) {beta : ℝ}
    (hb : 0≤beta) {t : ℝ} {z : ℂ} (hy : 0<z.im) (hheight : z.im≤2)
    (hcone : |z.re-t|≤3*z.im) :
    ENNReal.ofReal (‖resolventTransform nu z‖^beta)≤finiteCauchyConeEnvelope nu beta t := by
  have hz : z∈nontangentialCone 4 3 t := by
    apply mem_nontangentialCone.mpr
    refine ⟨hy,by nlinarith,?_⟩
    exact (ENNReal.ofReal_le_ofReal hheight).trans_lt (by norm_num)
  have h := ENNReal.rpow_le_rpow (le_nontangentialMaximalFunction (u:=resolventTransform nu) hz) hb
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb] at h
  exact h

#print axioms measurable_finiteCauchyConeEnvelope
#print axioms exists_weighted_finite_cauchy_cone_integral
#print axioms exists_weighted_finite_cauchy_cone_moment
#print axioms cauchy_norm_power_le_finite_cone_envelope

end Cantor.InverseSpectral.DirectCauchy
