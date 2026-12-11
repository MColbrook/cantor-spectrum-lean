module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.FixedLocalization
public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.WeakMoment

/-! # A genuine local weak-one bound for the required wider finite-height cones

The proof adapts TauCeti's attributed local weak-one argument, retaining
the actual cutoff and wider-cone constants. No weak bound is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology ENNReal Real

theorem exists_finite_height_local_weak_poisson_bound {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] :
    ∃C : ℝ≥0∞,C<∞ ∧ ∀g : ℝ→F,AEMeasurable (fun s => ‖g s‖ₑ) → ∀t : ℝ≥0∞,
      t*volume {x∈Icc (-1:ℝ) 1 | t<nontangentialMaximalFunction 4 3
        (upperHalfPlanePoissonLIntegral (volume.withDensity (fun s => ‖g s‖ₑ))) x}≤
        C*(∫⁻s,‖g s‖ₑ∂upperHalfPlanePoissonMeasure) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (24/Real.pi)
  let d : ℝ≥0∞ := 1025
  have hc : c<∞ := ENNReal.ofReal_lt_top
  have hd : d<∞ := by norm_num [d]
  have hvol : volume (Icc (-1:ℝ) 1)<∞ := measure_Icc_lt_top
  refine ⟨264*d+2*c*volume (Icc (-1:ℝ) 1),
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hd,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hc) hvol⟩,?_⟩
  intro g hg t
  let S : Set ℝ := Icc (-32) 32
  let N : ℝ≥0∞ := ∫⁻s,‖g s‖ₑ∂upperHalfPlanePoissonMeasure
  let A : Set ℝ := {x|t/2/33<maximalFunction volume (S.indicator g) x}
  let B : Set ℝ := {x∈Icc (-1:ℝ) 1 | t/2<c*N}
  have hsub : {x∈Icc (-1:ℝ) 1 | t<nontangentialMaximalFunction 4 3
      (upperHalfPlanePoissonLIntegral (volume.withDensity (fun s => ‖g s‖ₑ))) x}⊆A∪B := by
    intro x hx
    have hbound := finite_height_poisson_max_localization hg (abs_le.mpr hx.1)
    by_contra hn
    have hn' : ¬x∈A ∧ ¬x∈B := by simpa only [mem_union,not_or] using hn
    have hA : maximalFunction volume (S.indicator g) x≤t/2/33 := le_of_not_gt hn'.1
    have hB : c*N≤t/2 := le_of_not_gt (fun h => hn'.2 ⟨hx.1,h⟩)
    have hM : 33*maximalFunction volume (S.indicator g) x≤t/2 := by
      calc _≤33*(t/2/33) := mul_le_mul le_rfl hA zero_le zero_le
        _=t/2 := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    have hlt := hx.2.trans_le (hbound.trans (add_le_add hM hB))
    rw [ENNReal.add_halves] at hlt
    exact lt_irrefl _ hlt
  have hA : t*volume A≤264*d*N := by
    have hw := mul_measure_lt_maximalFunction_le volume (S.indicator g) (t/2/33)
    simp only [Module.finrank_self,pow_one] at hw
    have hcut : (∫⁻s,‖S.indicator g s‖ₑ)≤d*N := by
      simp_rw [eNorm_indicator_eq_indicator_eNorm]
      rw [lintegral_indicator measurableSet_Icc]
      have h := setLIntegral_Icc_le_mul_lintegral_upperHalfPlanePoissonMeasure
        (fun s => ‖g s‖ₑ) (32:ℝ)
      norm_num [S,d,N] at h ⊢
      exact h
    calc
      _=2*(33*(t/2/33*volume A)) := by
        rw [←mul_assoc 33,ENNReal.mul_div_cancel (by norm_num) (by norm_num),←mul_assoc,
          ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _≤2*(33*(4*(d*N))) := by
        exact mul_le_mul le_rfl (mul_le_mul le_rfl
          (hw.trans (mul_le_mul le_rfl hcut zero_le zero_le)) zero_le zero_le) zero_le zero_le
      _=264*d*N := by ring
  have hB : t*volume B≤2*c*volume (Icc (-1:ℝ) 1)*N := by
    by_cases h : t/2<c*N
    · have ht : t≤2*(c*N) := by
        calc t=2*(t/2) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
          _≤2*(c*N) := mul_le_mul le_rfl h.le zero_le zero_le
      have hsubset : B⊆Icc (-1:ℝ) 1 := fun x hx => hx.1
      calc _≤2*(c*N)*volume (Icc (-1:ℝ) 1) :=
            mul_le_mul ht (measure_mono hsubset) zero_le zero_le
        _=_ := by ring
    · have he : B=∅ := eq_empty_of_forall_notMem (fun x hx => h hx.2)
      simp only [he,measure_empty,mul_zero]
      exact zero_le
  calc
    _≤t*(volume A+volume B) := mul_le_mul le_rfl
      ((measure_mono hsub).trans (measure_union_le _ _)) zero_le zero_le
    _=t*volume A+t*volume B := mul_add _ _ _
    _≤264*d*N+2*c*volume (Icc (-1:ℝ) 1)*N := add_le_add hA hB
    _=_ := by ring

#print axioms exists_finite_height_local_weak_poisson_bound

end Cantor.InverseSpectral.DirectCauchy
