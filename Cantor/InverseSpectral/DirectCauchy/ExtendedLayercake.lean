module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A strict-superlevel layer-cake identity including infinite values

This is a direct Tonelli proof for actual extended nonnegative functions.
It includes points where the function is infinite, so later maximal
estimates do not assume almost-everywhere finiteness in order to prove it.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem volume_positive_levels_lt (a : ℝ≥0∞) :
    volume {t : ℝ|0<t ∧ ENNReal.ofReal t<a}=a := by
  by_cases ha : a=∞
  · rw [ha]
    have heq : {t : ℝ|0<t ∧ ENNReal.ofReal t<∞}=Ioi (0:ℝ) := by
      ext t
      simp only [mem_setOf_eq,ENNReal.ofReal_lt_top,and_true,mem_Ioi]
    rw [heq,Real.volume_Ioi]
  · have heq : {t : ℝ|0<t ∧ ENNReal.ofReal t<a}=Ioo (0:ℝ) a.toReal := by
      ext t
      by_cases ht : 0<t
      · simp only [mem_setOf_eq,mem_Ioo,ht,true_and]
        rw [←ENNReal.ofReal_toReal ha,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
        simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      · simp only [mem_setOf_eq,mem_Ioo,ht,false_and]
    rw [heq,Real.volume_Ioo,sub_zero,ENNReal.ofReal_toReal ha]

theorem lintegral_eq_strict_extended_layercake {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [SFinite mu] {f : α→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻x,f x ∂mu)=∫⁻t in Ioi (0:ℝ),mu {x|ENNReal.ofReal t<f x} := by
  let B : Set (α×ℝ) := {p|0<p.2 ∧ ENNReal.ofReal p.2<f p.1}
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst))
  let g : α→ℝ→ℝ≥0∞ := fun x t => B.indicator (fun _ => 1) (x,t)
  have hg : Measurable (Function.uncurry g) := measurable_const.indicator hB
  have hleft (x : α) : (∫⁻t,g x t)=f x := by
    have heq : (fun t => g x t)={t : ℝ|0<t ∧ ENNReal.ofReal t<f x}.indicator (fun _ => 1) := by
      funext t
      rfl
    rw [heq]
    have hs : MeasurableSet {t : ℝ|0<t ∧ ENNReal.ofReal t<f x} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    calc
      _ = volume {t : ℝ|0<t ∧ ENNReal.ofReal t<f x} := by
        simpa only [Pi.one_apply] using! (lintegral_indicator_one (μ:=volume) hs)
      _ = f x := volume_positive_levels_lt (f x)
  have hright (t : ℝ) : (∫⁻x,g x t ∂mu)=
      (Ioi (0:ℝ)).indicator (fun t => mu {x|ENNReal.ofReal t<f x}) t := by
    by_cases ht : 0<t
    · have heq : (fun x => g x t)={x|ENNReal.ofReal t<f x}.indicator (fun _ => 1) := by
        funext x
        simp only [g,B,Set.indicator,mem_setOf_eq,ht,true_and]
      rw [heq,lintegral_indicator (measurableSet_lt measurable_const hf),lintegral_const]
      simp only [one_mul,Measure.restrict_apply_univ]
      simp only [Set.indicator,mem_Ioi,ht,ite_true]
    · have heq : (fun x => g x t)=0 := by
        funext x
        simp only [g,B,Set.indicator,mem_setOf_eq,ht,false_and,ite_false,Pi.zero_apply]
      rw [heq]
      change (∫⁻x, (0:ℝ≥0∞) ∂mu)=_
      rw [lintegral_zero]
      simp only [Set.indicator,mem_Ioi,ht,ite_false]
  calc
    (∫⁻x,f x ∂mu)=(∫⁻x,(∫⁻t,g x t) ∂mu) := by simp only [hleft]
    _ = ∫⁻t,∫⁻x,g x t ∂mu := lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by simp only [hright,lintegral_indicator measurableSet_Ioi]

#print axioms volume_positive_levels_lt
#print axioms lintegral_eq_strict_extended_layercake

end Cantor.InverseSpectral.DirectCauchy
