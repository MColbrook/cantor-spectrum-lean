module

public import Cantor.InverseSpectral.InfiniteAbel.LogPotentialDifferential
public import Cantor.InverseSpectral.Comb.GapResolvent

/-! # The literal compact Cauchy transform has no nonreal zero

The genuine measure is pushed forward by the subtype inclusion. The
canonical resolvent transform equals the literal compact integral.
Its imaginary part is strictly positive in the upper half-plane for
every nonzero positive finite measure. Actual conjugation handles the
lower half-plane. Charge-free physical intervals are genuinely null.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open scoped Topology ComplexConjugate

def compactCauchyMeasure {K : Set ℝ} (mu : Measure K) : Measure ℝ := Measure.map Subtype.val mu

theorem compactCauchyMeasure_univ {K : Set ℝ} (mu : Measure K) :
    compactCauchyMeasure mu univ=mu univ := by
  rw [compactCauchyMeasure,Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  simp

theorem compactCauchyMeasure_ne_zero {K : Set ℝ} {mu : Measure K} (hmu : mu≠0) :
    compactCauchyMeasure mu≠0 := by
  intro heq
  have hpos := Measure.measure_univ_pos.mpr hmu
  rw [← compactCauchyMeasure_univ mu,heq] at hpos
  simpa using hpos

theorem resolventTransform_compactCauchyMeasure {K : Set ℝ} (mu : Measure K) (z : ℂ) :
    resolventTransform (compactCauchyMeasure mu) z=∫t : K,((t.val : ℂ)-z)⁻¹ ∂mu := by
  rw [resolventTransform_apply]
  simp_rw [Complex.resolvent_real_eq_inv]
  exact integral_map_of_stronglyMeasurable measurable_subtype_coe
    ((by fun_prop : Measurable (fun t : ℝ=>((t : ℂ)-z)⁻¹))).stronglyMeasurable

theorem compactCauchyMeasure_null_gap {K : Set ℝ} (mu : Measure K) {a b : ℝ}
    (hgap : Disjoint K (Ioo a b)) : compactCauchyMeasure mu (Ioo a b)=0 := by
  rw [compactCauchyMeasure,Measure.map_apply measurable_subtype_coe measurableSet_Ioo]
  have heq : Subtype.val ⁻¹' (Ioo a b)= (∅ : Set K) := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact Set.disjoint_left.mp hgap t.property ht
  rw [heq,measure_empty]

theorem im_resolventTransform_pos_of_upper {mu : Measure ℝ} [IsFiniteMeasure mu]
    (hmu : mu≠0) {z : ℂ} (hz : 0<z.im) : 0<(resolventTransform mu z).im := by
  have hint := integrable_resolvent_of_im_ne_zero (μ:=mu) hz.ne'
  let g : ℝ → ℝ := fun t=>(resolvent (R:=ℝ) z t).im
  have hg : ∀t,0<g t := by
    intro t
    dsimp only [g]
    rw [Complex.im_resolvent_real]
    exact div_pos hz (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hz))
  have hgi : Integrable g mu := by
    simpa only [RCLike.im_eq_complex_im] using! hint.im
  have hsupp : Function.support g=univ := by
    apply eq_univ_of_forall
    intro t
    exact ne_of_gt (hg t)
  have hpos : 0<∫t,g t∂mu := (integral_pos_iff_support_of_nonneg (fun t=>(hg t).le) hgi).mpr (by
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr hmu)
  have him : (resolventTransform mu z).im=∫t,g t∂mu := by
    rw [resolventTransform_apply]
    convert! (Complex.imCLM.integral_comp_comm hint).symm using 1
  rw [him]
  exact hpos

theorem resolventTransform_ne_zero_of_im_ne_zero {mu : Measure ℝ} [IsFiniteMeasure mu]
    (hmu : mu≠0) {z : ℂ} (hz : z.im≠0) : resolventTransform mu z≠0 := by
  intro hzero
  by_cases hzpos : 0<z.im
  · have hpos := im_resolventTransform_pos_of_upper hmu hzpos
    rw [hzero,zero_im] at hpos
    exact (lt_irrefl _ hpos)
  · have hzneg : z.im<0 := (lt_or_eq_of_le (le_of_not_gt hzpos)).resolve_right hz
    have hcz : 0<(conj z).im := by simpa only [conj_im,neg_pos] using hzneg
    have hpos := im_resolventTransform_pos_of_upper hmu hcz
    rw [mu.resolventTransform_conj,hzero,map_zero,zero_im] at hpos
    exact (lt_irrefl _ hpos)

#print axioms compactCauchyMeasure_univ
#print axioms compactCauchyMeasure_ne_zero
#print axioms resolventTransform_compactCauchyMeasure
#print axioms compactCauchyMeasure_null_gap
#print axioms im_resolventTransform_pos_of_upper
#print axioms resolventTransform_ne_zero_of_im_ne_zero

end Cantor.InverseSpectral.InfiniteAbel
