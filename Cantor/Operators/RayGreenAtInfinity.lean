module

public import Cantor.Operators.RayMartinComparison
public import Cantor.Operators.RayGreenExpansion

/-! # Actual slit-ray Green boundary values and decay at infinity

The explicit kernel vanishes on the entire removed ray and decays at
planar infinity. These facts identify the ray lower comparator for the
actual finite Denjoy exhaustion, including real exterior directions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped Topology

theorem isClosed_realRay (B : ℝ) : IsClosed (realRay B) :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

theorem rayRoot_re_eq_zero_of_mem_realRay {B : ℝ} {z : ℂ} (hz : z∈realRay B) :
    (rayRoot B z).re=0 := by
  have hreal : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hz.1])
  rw [rayRoot_re,hreal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hz.2)]
  simp

theorem rayGreen_eq_zero_of_mem_realRay {B p : ℝ} (hp : p<B) {z : ℂ} (hz : z∈realRay B) :
    rayGreen B p z=0 := by
  let a := Real.sqrt (B-p)
  let w := rayRoot B z
  have ha : 0<a := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have ha2 : (a:ℂ)^2=((B-p:ℝ):ℂ) := by exact_mod_cast Real.sq_sqrt (sub_pos.mpr hp).le
  have hwre : w.re=0 := rayRoot_re_eq_zero_of_mem_realRay hz
  have hnorm : ‖w-(a:ℂ)‖=‖w+(a:ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,add_re,add_im,
      ofReal_re,ofReal_im,sub_zero,add_zero,hwre]
    ring
  have hprod : (w+(a:ℂ))*(w-(a:ℂ))=(p:ℂ)-z := by
    calc
      _ = w^2-(a:ℂ)^2 := by ring
      _ = _ := by rw [rayRoot_sq,ha2];push_cast;ring
  have heq : ‖z-(p:ℂ)‖=‖w+(a:ℂ)‖^2 := by
    rw [norm_sub_rev,←hprod,norm_mul,hnorm,pow_two]
  change 2*Real.log ‖w+(a:ℂ)‖-Real.log ‖z-(p:ℂ)‖=0
  rw [heq,Real.log_pow]
  ring

theorem rayGreen_eq_inverse_root_log_ratio {B p : ℝ} (hp : p<B) {z : ℂ}
    (hw : rayRoot B z≠0) (hz : z≠(p:ℂ)) :
    rayGreen B p z=
      Real.log ‖1+(Real.sqrt (B-p):ℂ)/rayRoot B z‖-
      Real.log ‖1-(Real.sqrt (B-p):ℂ)/rayRoot B z‖ := by
  let a := Real.sqrt (B-p)
  let w := rayRoot B z
  have ha : 0<a := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have ha2 : (a:ℂ)^2=((B-p:ℝ):ℂ) := by exact_mod_cast Real.sq_sqrt (sub_pos.mpr hp).le
  have hprod : (w+(a:ℂ))*(w-(a:ℂ))=(p:ℂ)-z := by
    calc
      _ = w^2-(a:ℂ)^2 := by ring
      _ = _ := by rw [rayRoot_sq,ha2];push_cast;ring
  have hwp : w+(a:ℂ)≠0 := rayRoot_add_ne_zero B ha z
  have hwm : w-(a:ℂ)≠0 := by
    intro hzero
    rw [hzero,mul_zero] at hprod
    exact hz (sub_eq_zero.mp hprod.symm).symm
  have hw0 : w≠0 := hw
  have hplus : 1+(a:ℂ)/w=(w+(a:ℂ))/w := by field_simp [hw0] <;> ring
  have hminus : 1-(a:ℂ)/w=(w-(a:ℂ))/w := by field_simp [hw0] <;> ring
  have hlog : Real.log ‖z-(p:ℂ)‖=Real.log ‖w+(a:ℂ)‖+Real.log ‖w-(a:ℂ)‖ := by
    rw [norm_sub_rev,←hprod,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hwp) (norm_ne_zero_iff.mpr hwm)]
  change 2*Real.log ‖w+(a:ℂ)‖-Real.log ‖z-(p:ℂ)‖=_
  change _=Real.log ‖1+(a:ℂ)/w‖-Real.log ‖1-(a:ℂ)/w‖
  rw [hplus,hminus,norm_div,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hwp) (norm_ne_zero_iff.mpr hw),
    Real.log_div (norm_ne_zero_iff.mpr hwm) (norm_ne_zero_iff.mpr hw),hlog]
  ring

theorem tendsto_rayRoot_cobounded (B : ℝ) :
    Tendsto (rayRoot B) (cobounded ℂ) (cobounded ℂ) := by
  rw [←tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (b^2+|B|)] with z hz
  have hnorm := norm_sub_norm_le z (B:ℂ)
  rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs] at hnorm
  have hs := norm_rayRoot_sq B z
  nlinarith [norm_nonneg (rayRoot B z)]

theorem tendsto_rayGreen_cobounded {B p : ℝ} (hp : p<B) :
    Tendsto (rayGreen B p) (cobounded ℂ) (𝓝 0) := by
  have hi := (tendsto_inv₀_cobounded.comp (tendsto_rayRoot_cobounded B)).const_mul (Real.sqrt (B-p):ℂ)
  simp only [mul_zero] at hi
  have hplus : Tendsto (fun z : ℂ=>Real.log ‖1+(Real.sqrt (B-p):ℂ)/rayRoot B z‖)
      (cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv,add_zero,norm_one,Real.log_one,Function.comp_apply] using
      (tendsto_const_nhds.add hi).norm.log (by norm_num : ‖(1:ℂ)+0‖≠0)
  have hminus : Tendsto (fun z : ℂ=>Real.log ‖1-(Real.sqrt (B-p):ℂ)/rayRoot B z‖)
      (cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv,sub_zero,norm_one,Real.log_one,Function.comp_apply] using
      (tendsto_const_nhds.sub hi).norm.log (by norm_num : ‖(1:ℂ)-0‖≠0)
  have hlim := hplus.sub hminus
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [(tendsto_norm_cobounded_atTop.comp (tendsto_rayRoot_cobounded B)).eventually_gt_atTop 0,
    tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖(p:ℂ)‖] with z hw hz
  have hzp : z≠(p:ℂ) := by intro h;rw [h] at hz;exact (lt_irrefl _ hz)
  exact (rayGreen_eq_inverse_root_log_ratio hp (norm_pos_iff.mp hw) hzp).symm

theorem continuousOn_rayGreen {B p : ℝ} (hp : p<B) :
    ContinuousOn (rayGreen B p) {(p:ℂ)}ᶜ := by
  apply (continuous_rayGreenCorrection hp).continuousOn.sub
  intro z hz
  exact (continuousAt_poleLog hz).continuousWithinAt

#print axioms isClosed_realRay
#print axioms rayRoot_re_eq_zero_of_mem_realRay
#print axioms rayGreen_eq_zero_of_mem_realRay
#print axioms rayGreen_eq_inverse_root_log_ratio
#print axioms tendsto_rayRoot_cobounded
#print axioms tendsto_rayGreen_cobounded
#print axioms continuousOn_rayGreen

end Cantor.Operators
