module

public import Cantor.Operators.LogNormRemainder

/-! # Exact uniform first-order expansion of the actual slit-ray Green kernel

The literal kernel is rewritten as the difference of two actual log
norms. The pinned kernel-checked complex-log quadratic bound controls
the error uniformly when the root is at most half the pole-root size.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped Topology

theorem log_ratio_factors_ne_zero {u : ℂ} (hu : ‖u‖≤1/2) : 1+u≠0 ∧ 1-u≠0 := by
  constructor
  · intro h
    have heq : u= -1 := by linear_combination h
    rw [heq] at hu
    norm_num at hu
  · intro h
    have heq : u=1 := (sub_eq_zero.mp h).symm
    rw [heq] at hu
    norm_num at hu

theorem rayGreen_eq_log_norm_ratio {B p : ℝ} (hp : p<B) (z : ℂ)
    (hsmall : ‖rayRoot B z‖≤Real.sqrt (B-p)/2) :
    rayGreen B p z=
      Real.log ‖1+rayRoot B z/(Real.sqrt (B-p):ℂ)‖-
      Real.log ‖1-rayRoot B z/(Real.sqrt (B-p):ℂ)‖ := by
  let a := Real.sqrt (B-p)
  let w := rayRoot B z
  have ha : 0<a := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have haC : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  have ha2 : (a:ℂ)^2=((B-p:ℝ):ℂ) := by exact_mod_cast Real.sq_sqrt (sub_pos.mpr hp).le
  have hu : ‖w/(a:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact (div_le_iff₀ ha).mpr (by dsimp only [w,a];linarith)
  have hpm := log_ratio_factors_ne_zero hu
  have hplus : 1+w/(a:ℂ)=(w+(a:ℂ))/(a:ℂ) := by field_simp;ring
  have hminus : 1-w/(a:ℂ)= -((w-(a:ℂ))/(a:ℂ)) := by field_simp;ring
  have hwp : w+(a:ℂ)≠0 := rayRoot_add_ne_zero B ha z
  have hwm : w-(a:ℂ)≠0 := by
    intro hzero
    apply hpm.2
    rw [hminus,hzero,zero_div,neg_zero]
  have hprod : (w+(a:ℂ))*(w-(a:ℂ))=(p:ℂ)-z := by
    calc
      _ = w^2-(a:ℂ)^2 := by ring
      _ = _ := by rw [rayRoot_sq,ha2];push_cast;ring
  have hlog : Real.log ‖z-(p:ℂ)‖=Real.log ‖w+(a:ℂ)‖+Real.log ‖w-(a:ℂ)‖ := by
    rw [norm_sub_rev,←hprod,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hwp) (norm_ne_zero_iff.mpr hwm)]
  change 2*Real.log ‖w+(a:ℂ)‖-Real.log ‖z-(p:ℂ)‖=_
  change _=Real.log ‖1+w/(a:ℂ)‖-Real.log ‖1-w/(a:ℂ)‖
  rw [hplus,hminus,norm_neg,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    Real.log_div (norm_ne_zero_iff.mpr hwp) ha.ne',Real.log_div (norm_ne_zero_iff.mpr hwm) ha.ne',hlog]
  ring

theorem abs_pole_root_scaled_rayGreen_sub_re_le {B p : ℝ} (hp : p<B) (z : ℂ)
    (hsmall : ‖rayRoot B z‖≤Real.sqrt (B-p)/2) :
    |(Real.sqrt (B-p)/2)*rayGreen B p z-(rayRoot B z).re|≤
      ‖rayRoot B z‖^2/Real.sqrt (B-p) := by
  let a := Real.sqrt (B-p)
  let w := rayRoot B z
  have ha : 0<a := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hu : ‖w/(a:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact (div_le_iff₀ ha).mpr (by dsimp only [a,w];linarith)
  have hr := abs_log_norm_ratio_sub_two_re_le hu
  have hre : (w/(a:ℂ)).re=w.re/a := by simp only [Complex.div_ofReal_re]
  have hnorm : ‖w/(a:ℂ)‖=‖w‖/a := by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  rw [hre,hnorm,←rayGreen_eq_log_norm_ratio hp z hsmall] at hr
  have heq : (a/2)*rayGreen B p z-w.re=(a/2)*(rayGreen B p z-2*(w.re/a)) := by
    field_simp
  change |(a/2)*rayGreen B p z-w.re|≤‖w‖^2/a
  rw [heq,abs_mul,abs_of_pos (half_pos ha)]
  apply (mul_le_mul_of_nonneg_left hr (half_pos ha).le).trans_eq
  field_simp

#print axioms log_ratio_factors_ne_zero
#print axioms rayGreen_eq_log_norm_ratio
#print axioms abs_pole_root_scaled_rayGreen_sub_re_le

end Cantor.Operators
