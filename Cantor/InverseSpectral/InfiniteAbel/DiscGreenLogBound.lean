module

public import Cantor.InverseSpectral.InfiniteAbel.HerglotzNormBound
public import Cantor.InverseSpectral.InfiniteAbel.GreenLogDiscExtension

/-! # Uniform interior control of actual local Green logarithms

Affine rescaling and the proved canonical Herglotz representation bound
control a holomorphic negative-real-part logarithm on a smaller disc by
its actual value at the centre, including an arbitrary imaginary part.
This estimate supports normal convergence after gap continuation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open scoped Topology

theorem negative_real_disc_norm_le_center {L : ℂ→ℂ} {a z : ℂ} {R rho : ℝ}
    (hR : 0<R) (hL : AnalyticOnNhd ℂ L (ball a R))
    (hre : ∀w∈ball a R,(L w).re≤0) (hr0 : 0≤rho) (hr1 : rho<1)
    (hz : ‖z-a‖≤rho*R) :
    ‖L z‖≤((1+rho)/(1-rho)+1)*‖L a‖ := by
  let F : ℂ→ℂ := fun w=> -L (a+(R : ℂ)*w)+I*((L a).im : ℂ)
  have hmap {w : ℂ} (hw : w∈ball (0 : ℂ) 1) : a+(R : ℂ)*w∈ball a R := by
    have hw' : ‖w‖<1 := by simpa only [mem_ball,dist_zero_right] using hw
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hw' hR
  have hF : DifferentiableOn ℂ F (ball 0 1) := by
    intro w hw
    have hAffine : AnalyticAt ℂ (fun t : ℂ=>a+(R : ℂ)*t) w := by fun_prop
    have hcomp : AnalyticAt ℂ (fun t : ℂ=>L (a+(R : ℂ)*t)) w :=
      (hL _ (hmap hw)).comp_of_eq hAffine rfl
    exact (hcomp.neg.add analyticAt_const).differentiableAt.differentiableWithinAt
  have hFRe : ∀w∈ball (0 : ℂ) 1,0≤(F w).re := by
    intro w hw
    change 0≤(-L (a+(R : ℂ)*w)+I*((L a).im : ℂ)).re
    simp only [add_re,neg_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_zero,add_zero]
    exact neg_nonneg.mpr (hre _ (hmap hw))
  have hF0 : F 0= -L a+I*((L a).im : ℂ) := by simp only [F,mul_zero,add_zero]
  have hF0im : (F 0).im=0 := by rw [hF0];simp
  have hF0re : (F 0).re= -(L a).re := by rw [hF0];simp
  let w : ℂ := (z-a)/(R : ℂ)
  have hw : ‖w‖≤rho := by
    change ‖(z-a)/(R : ℂ)‖≤rho
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,div_le_iff₀ hR]
    exact hz
  have hb := positive_real_disk_norm_le_center hF hFRe hF0im hr0 hr1 hw
  have hRa : (R : ℂ)≠0 := by exact_mod_cast hR.ne'
  have hFz : F w= -L z+I*((L a).im : ℂ) := by
    have harg : a+(R : ℂ)*w=z := by dsimp only [w];field_simp;ring
    change -L (a+(R : ℂ)*w)+I*((L a).im : ℂ)=_
    rw [harg]
  have hIdent : L z= -F w+I*((L a).im : ℂ) := by rw [hFz];ring
  have hK : 0≤(1+rho)/(1-rho) := by positivity
  have hReBound : -(L a).re≤‖L a‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  calc
    ‖L z‖≤‖F w‖+|(L a).im| := by
      rw [hIdent]
      simpa only [norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using
        norm_add_le (-F w) (I*((L a).im : ℂ))
    _≤((1+rho)/(1-rho))*‖L a‖+‖L a‖ :=
      add_le_add (hb.trans (by rw [hF0re];exact mul_le_mul_of_nonneg_left hReBound hK))
        (Complex.abs_im_le_norm _)
    _=((1+rho)/(1-rho)+1)*‖L a‖ := by ring

#print axioms negative_real_disc_norm_le_center

end Cantor.InverseSpectral.InfiniteAbel
