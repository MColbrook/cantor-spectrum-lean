module

public import Cantor.Operators.GreenPoleVariable
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The actual principal square root of the complement of a real ray

Although the root itself jumps across the removed ray, the norm of its
sum with a positive real number is continuous on the entire plane. This
supplies a genuine continuous harmonic majorant for Green exhaustion.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology

def realRay (B : ℝ) : Set ℂ := {z | z.im=0 ∧ B≤z.re}

def rayRoot (B : ℝ) (z : ℂ) : ℂ := Complex.sqrt ((B:ℂ)-z)

theorem rayRoot_sq (B : ℝ) (z : ℂ) : rayRoot B z^2=(B:ℂ)-z := by
  exact Complex.cpow_nat_inv_pow _ (n := 2) (by decide)

theorem rayRoot_re (B : ℝ) (z : ℂ) :
    (rayRoot B z).re=Real.sqrt ((‖(B:ℂ)-z‖+B-z.re)/2) := by
  unfold rayRoot
  rw [Complex.sqrt_eq_real_add_ite]
  split_ifs <;> simp only [one_mul,neg_one_mul,neg_mul,add_re,ofReal_re,mul_re,mul_im,
    I_re,I_im,ofReal_im,neg_im,neg_re,mul_zero,zero_mul,sub_zero,zero_add,add_zero,neg_zero,sub_re]
    <;> congr 2 <;> ring

theorem rayRoot_re_nonneg (B : ℝ) (z : ℂ) : 0≤(rayRoot B z).re := by
  rw [rayRoot_re]
  exact Real.sqrt_nonneg _

theorem continuous_rayRoot_re (B : ℝ) : Continuous (fun z=>(rayRoot B z).re) := by
  simp_rw [rayRoot_re]
  fun_prop

theorem norm_rayRoot_sq (B : ℝ) (z : ℂ) : ‖rayRoot B z‖^2=‖(B:ℂ)-z‖ := by
  rw [←norm_pow,rayRoot_sq]

theorem norm_rayRoot_add_sq (B a : ℝ) (z : ℂ) :
    ‖rayRoot B z+(a:ℂ)‖^2=‖(B:ℂ)-z‖+a^2+2*a*(rayRoot B z).re := by
  have h := norm_rayRoot_sq B z
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [add_re,add_im,ofReal_re,ofReal_im,add_zero]
  nlinarith

theorem continuous_norm_rayRoot_add (B a : ℝ) :
    Continuous (fun z=>‖rayRoot B z+(a:ℂ)‖) := by
  have heq : (fun z=>‖rayRoot B z+(a:ℂ)‖)=
      (fun z=>Real.sqrt (‖(B:ℂ)-z‖+a^2+2*a*(rayRoot B z).re)) := by
    funext z
    rw [←norm_rayRoot_add_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [heq]
  exact (((continuous_const.sub continuous_id).norm.add continuous_const).add
    (continuous_const.mul (continuous_rayRoot_re B))).sqrt

theorem rayRoot_add_ne_zero (B : ℝ) {a : ℝ} (ha : 0<a) (z : ℂ) :
    rayRoot B z+(a:ℂ)≠0 := by
  intro h
  have := congrArg Complex.re h
  simp only [add_re,ofReal_re,zero_re] at this
  linarith [rayRoot_re_nonneg B z]

theorem analyticAt_rayRoot {B : ℝ} {z : ℂ} (hz : z∉realRay B) :
    AnalyticAt ℂ (rayRoot B) z := by
  have hw : (B:ℂ)-z∈Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : z.im=0
    · left
      have hlt : z.re<B := lt_of_not_ge (fun h=>hz ⟨him,h⟩)
      simpa only [sub_re,ofReal_re] using sub_pos.mpr hlt
    · right
      simpa only [sub_im,ofReal_im,zero_sub,neg_ne_zero] using him
  exact (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hw).comp
    (analyticAt_const.sub analyticAt_id)

#print axioms rayRoot_sq
#print axioms rayRoot_re
#print axioms rayRoot_re_nonneg
#print axioms continuous_rayRoot_re
#print axioms norm_rayRoot_sq
#print axioms norm_rayRoot_add_sq
#print axioms continuous_norm_rayRoot_add
#print axioms rayRoot_add_ne_zero
#print axioms analyticAt_rayRoot

end Cantor.Operators
