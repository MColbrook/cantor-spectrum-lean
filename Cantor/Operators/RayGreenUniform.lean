module

public import Cantor.Operators.RayGreenExpansion
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Kernel-checked uniform Martin asymptotics of the actual ray Green kernel

The explicit error is polynomial in the root size and decays as 1/y.
It yields uniform convergence on every actual bounded closed ball.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped Topology

theorem abs_scaled_rayGreen_sub_re_le {B y : ℝ} (hB : 0≤B) (hy : 0<y) (z : ℂ)
    (hsmall : ‖rayRoot B z‖≤y/2) :
    |(y/2)*rayGreen B (-(y^2)) z-(rayRoot B z).re|≤
      ‖rayRoot B z‖^2/y+B*‖rayRoot B z‖/y^2 := by
  let a := Real.sqrt (B+y^2)
  let w := rayRoot B z
  have ha : 0<a := Real.sqrt_pos.mpr (by nlinarith)
  have ha2 : a^2=B+y^2 := Real.sq_sqrt (by nlinarith)
  have hay : y≤a := by nlinarith [Real.sqrt_nonneg (B+y^2)]
  have hp : -(y^2)<B := by nlinarith
  have hbase : |(a/2)*rayGreen B (-(y^2)) z-w.re|≤‖w‖^2/a := by
    simpa only [sub_neg_eq_add,a,w] using abs_pole_root_scaled_rayGreen_sub_re_le hp z
      (by simpa only [sub_neg_eq_add] using hsmall.trans (div_le_div_of_nonneg_right hay (by norm_num)))
  have hratio0 : 0≤y/a := div_nonneg hy.le ha.le
  have hratio1 : y/a≤1 := (div_le_one ha).mpr hay
  have hraterr : 1-y/a=B/(a*(a+y)) := by
    field_simp [ha.ne',(add_pos ha hy).ne']
    nlinarith
  have hden : y^2≤a*(a+y) := by nlinarith
  have hratbound : 1-y/a≤B/y^2 := by
    rw [hraterr]
    exact div_le_div_of_nonneg_left hB (sq_pos_of_pos hy) hden
  have heq : (y/2)*rayGreen B (-(y^2)) z-w.re=
      (y/a)*((a/2)*rayGreen B (-(y^2)) z-w.re)-(1-y/a)*w.re := by
    field_simp [ha.ne']
    ring
  have hfirst : (y/a)*|(a/2)*rayGreen B (-(y^2)) z-w.re|≤‖w‖^2/y := by
    calc
      _ ≤ (y/a)*(‖w‖^2/a) := mul_le_mul_of_nonneg_left hbase hratio0
      _ ≤ 1*(‖w‖^2/a) := mul_le_mul_of_nonneg_right hratio1 (div_nonneg (sq_nonneg _) ha.le)
      _ ≤ _ := by simpa only [one_mul] using div_le_div_of_nonneg_left (sq_nonneg ‖w‖) hy hay
  have hsecond : (1-y/a)*|w.re|≤B*‖w‖/y^2 := by
    calc
      _ ≤ (B/y^2)*‖w‖ := mul_le_mul hratbound (Complex.abs_re_le_norm w) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [heq]
  calc
    _ ≤ |(y/a)*((a/2)*rayGreen B (-(y^2)) z-w.re)|+|(1-y/a)*w.re| := abs_sub _ _
    _ = (y/a)*|(a/2)*rayGreen B (-(y^2)) z-w.re|+(1-y/a)*|w.re| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hratio0,abs_of_nonneg (sub_nonneg.mpr hratio1)]
    _ ≤ _ := add_le_add hfirst hsecond

theorem norm_rayRoot_le_ball_constant {B R : ℝ} (hB : 0≤B) (hR : 0≤R) {z : ℂ} (hz : ‖z‖≤R) :
    ‖rayRoot B z‖≤1+B+R := by
  have hnorm : ‖(B:ℂ)-z‖≤B+R := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
    linarith
  have hs := norm_rayRoot_sq B z
  nlinarith [norm_nonneg (rayRoot B z)]

theorem tendstoUniformlyOn_scaled_rayGreen {B R : ℝ} (hB : 0≤B) (hR : 0≤R) :
    TendstoUniformlyOn (fun y : ℝ=>fun z=>(y/2)*rayGreen B (-(y^2)) z)
      (fun z=>(rayRoot B z).re) atTop (closedBall (0:ℂ) R) := by
  let C := 1+B+R
  have hC : 0<C := by dsimp [C];linarith
  have hlim : Tendsto (fun y : ℝ=>C^2/y+B*C/y^2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,zero_pow (by decide : 2≠0),mul_zero,add_zero] using
      (tendsto_inv_atTop_zero.const_mul (C^2)).add ((tendsto_inv_atTop_zero.pow 2).const_mul (B*C))
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  have herr := (tendsto_order.mp hlim).2 epsilon hepsilon
  filter_upwards [herr,eventually_ge_atTop (max 1 (2*C))] with y hyerr hy z hz
  have hypos : 0<y := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hy)
  have hylarge : 2*C≤y := (le_max_right _ _).trans hy
  have hzR : ‖z‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hz
  have hzC : ‖rayRoot B z‖≤C := norm_rayRoot_le_ball_constant hB hR hzR
  rw [Real.dist_eq,abs_sub_comm]
  apply (abs_scaled_rayGreen_sub_re_le hB hypos z (by linarith)).trans_lt
  apply lt_of_le_of_lt _ hyerr
  apply add_le_add
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzC 2) hypos.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzC hB) (sq_nonneg y)

#print axioms abs_scaled_rayGreen_sub_re_le
#print axioms norm_rayRoot_le_ball_constant
#print axioms tendstoUniformlyOn_scaled_rayGreen

end Cantor.Operators
