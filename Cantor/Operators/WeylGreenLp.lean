module

public import Cantor.Operators.WeylGreenClassical
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Actual L² Green action from half-line L² solutions and compact forcing

Outside an interval containing the forcing, the actual Green action is an
explicit constant times the corresponding half-line solution. On the compact
middle interval continuity supplies square integrability. This proves actual
global L² membership without assuming a global exponential kernel bound.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set

theorem weylGreenAction_left {u du v dv f : ℝ → ℂ} {R x : ℝ}
    (hzero : ∀ t, t ≤ -R ∨ R ≤ t → f t=0)
    (hvf : Integrable (fun t => v t*f t)) (hx : x ≤ -R) :
    weylGreenAction u du v dv f x =
      (-(∫ t : ℝ, v t*f t)/weylWronskian u du v dv)*u x := by
  have hIic (w : ℝ → ℂ) : (∫ t in Iic x, w t*f t)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [hzero t (Or.inl (ht.trans hx)),mul_zero]
    rfl
  have hsplit := intervalIntegral.integral_Iic_add_Ioi
    (hvf.integrableOn (s := Iic x)) (hvf.integrableOn (s := Ioi x))
  rw [hIic,zero_add] at hsplit
  dsimp [weylGreenAction]
  rw [hIic,hsplit]
  ring

theorem weylGreenAction_right {u du v dv f : ℝ → ℂ} {R x : ℝ}
    (hzero : ∀ t, t ≤ -R ∨ R ≤ t → f t=0)
    (huf : Integrable (fun t => u t*f t)) (hx : R ≤ x) :
    weylGreenAction u du v dv f x =
      (-(∫ t : ℝ, u t*f t)/weylWronskian u du v dv)*v x := by
  have hIoi (w : ℝ → ℂ) : (∫ t in Ioi x, w t*f t)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hzero t (Or.inr (hx.trans ht.le)),mul_zero]
    rfl
  have hsplit := intervalIntegral.integral_Iic_add_Ioi
    (huf.integrableOn (s := Iic x)) (huf.integrableOn (s := Ioi x))
  rw [hIoi,add_zero] at hsplit
  dsimp [weylGreenAction]
  rw [hIoi,hsplit]
  ring

theorem memLp_weylGreenAction_of_supported_forcing {u du v dv f : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (hzero : ∀ t, t ≤ -R ∨ R ≤ t → f t=0)
    (huf : Integrable (fun t => u t*f t)) (hvf : Integrable (fun t => v t*f t))
    (huLp : MemLp u 2 (volume.restrict (Iic 0)))
    (hvLp : MemLp v 2 (volume.restrict (Ioi 0)))
    (hGc : Continuous (weylGreenAction u du v dv f)) :
    MemLp (weylGreenAction u du v dv f) 2 volume := by
  let G := weylGreenAction u du v dv f
  let cL : ℂ := -(∫ t : ℝ, v t*f t)/weylWronskian u du v dv
  let cR : ℂ := -(∫ t : ℝ, u t*f t)/weylWronskian u du v dv
  have huInt : IntegrableOn (fun x => ‖u x‖^2) (Iic (0:ℝ)) :=
    (memLp_two_iff_integrable_sq_norm huLp.aestronglyMeasurable).mp huLp
  have hvInt : IntegrableOn (fun x => ‖v x‖^2) (Ioi (0:ℝ)) :=
    (memLp_two_iff_integrable_sq_norm hvLp.aestronglyMeasurable).mp hvLp
  have hLbase := huInt.mono_set (Iic_subset_Iic.mpr (by linarith : -R ≤ 0))
  have hRbase := hvInt.mono_set (show Ioi R ⊆ Ioi (0:ℝ) from fun _ hx => hR.trans hx)
  have hL : IntegrableOn (fun x => ‖G x‖^2) (Iic (-R)) := by
    apply (hLbase.const_mul (‖cL‖^2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    change ‖cL‖^2*‖u x‖^2 = ‖weylGreenAction u du v dv f x‖^2
    rw [weylGreenAction_left hzero hvf hx,norm_mul,mul_pow]
  have hRight : IntegrableOn (fun x => ‖G x‖^2) (Ioi R) := by
    apply (hRbase.const_mul (‖cR‖^2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change ‖cR‖^2*‖v x‖^2 = ‖weylGreenAction u du v dv f x‖^2
    rw [weylGreenAction_right hzero huf hx.le,norm_mul,mul_pow]
  have hMiddle : IntegrableOn (fun x => ‖G x‖^2) (Icc (-R) R) :=
    (hGc.norm.pow 2).integrableOn_Icc
  have hAll := (hL.union hMiddle).union hRight
  have hcover : Iic (-R) ∪ Icc (-R) R ∪ Ioi R = (univ:Set ℝ) := by
    ext x
    simp only [mem_union,mem_Iic,mem_Icc,mem_Ioi,mem_univ,iff_true]
    by_cases hleft : x ≤ -R
    · exact Or.inl (Or.inl hleft)
    · by_cases hright : x ≤ R
      · exact Or.inl (Or.inr ⟨le_of_lt (lt_of_not_ge hleft),hright⟩)
      · exact Or.inr (lt_of_not_ge hright)
  rw [hcover,integrableOn_univ] at hAll
  exact (memLp_two_iff_integrable_sq_norm hGc.aestronglyMeasurable).mpr hAll

theorem exists_pos_strict_support_interval {f : ℝ → ℂ} (hfs : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, x ≤ -R ∨ R ≤ x → f x=0 := by
  obtain ⟨B,hBpos,hB⟩ := hfs.isBounded.exists_pos_norm_le
  refine ⟨B+1,by linarith,fun x hx => ?_⟩
  by_contra hfx
  have hxs : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from hfx)
  have hbound := hB x hxs
  rw [Real.norm_eq_abs] at hbound
  have habs := abs_le.mp hbound
  rcases hx with hleft | hright <;> linarith

theorem memLp_weylGreenAction_of_compact_forcing {u du v dv f : ℝ → ℂ}
    (hfs : HasCompactSupport f)
    (huf : Integrable (fun t => u t*f t)) (hvf : Integrable (fun t => v t*f t))
    (huLp : MemLp u 2 (volume.restrict (Iic 0)))
    (hvLp : MemLp v 2 (volume.restrict (Ioi 0)))
    (hGc : Continuous (weylGreenAction u du v dv f)) :
    MemLp (weylGreenAction u du v dv f) 2 volume := by
  obtain ⟨R,hR,hzero⟩ := exists_pos_strict_support_interval hfs
  exact memLp_weylGreenAction_of_supported_forcing hR hzero huf hvf huLp hvLp hGc

end Cantor.Operators

#print axioms Cantor.Operators.weylGreenAction_left
#print axioms Cantor.Operators.weylGreenAction_right
#print axioms Cantor.Operators.memLp_weylGreenAction_of_supported_forcing
#print axioms Cantor.Operators.exists_pos_strict_support_interval
#print axioms Cantor.Operators.memLp_weylGreenAction_of_compact_forcing
