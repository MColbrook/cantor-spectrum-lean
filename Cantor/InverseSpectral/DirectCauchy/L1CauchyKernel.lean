module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Cauchy
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Actual Cauchy transforms of integrable boundary functions

The L¹ off-axis bound and holomorphy are proved for the genuine Bochner
integral. The local parameter-integral argument follows the canonical
TauCeti Hardy.Cauchy proof, replacing its L² integrability step by the
canonical L¹ bounded-resolvent-kernel theorem. No derivative/interchange
or analyticity premise is added to the transform.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Topology

theorem norm_L1_cauchy_integral_le {f : ℝ→ℂ} (hf : Integrable f) {w : ℂ}
    (hw : w.im≠0) :
    ‖∫t : ℝ,f t/((t:ℂ)-w)‖≤(∫t : ℝ,‖f t‖)/|w.im| := by
  have hpos : 0< |w.im| := abs_pos.mpr hw
  calc
    _ ≤ ∫t : ℝ,‖f t/((t:ℂ)-w)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫t : ℝ,‖f t‖/|w.im| := by
      apply integral_mono (integrable_div_ofReal_sub hf hw).norm (hf.norm.div_const _)
      intro t
      dsimp only
      rw [norm_div]
      apply div_le_div_of_nonneg_left (norm_nonneg _) hpos
      simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using
        Complex.abs_im_le_norm ((t:ℂ)-w)
    _ = _ := integral_div _ _

theorem differentiableOn_L1_cauchy_integral {f : ℝ→ℂ} (hf : Integrable f) :
    DifferentiableOn ℂ (fun w : ℂ => ∫t : ℝ,f t/((t:ℂ)-w)) {w : ℂ|w.im≠0} := by
  intro w0 hw0
  have hw0' : w0.im≠0 := hw0
  have hpos : 0< |w0.im| /2 := half_pos (abs_pos.mpr hw0')
  have hnear {w : ℂ} (hw : w∈ball w0 (|w0.im| /2)) (t : ℝ) :
      ‖(t:ℂ)-w0‖≤2*‖(t:ℂ)-w‖ := by
    rw [Metric.mem_ball,dist_eq_norm] at hw
    have h1 : |w0.im-w.im| ≤‖w-w0‖ := by
      simpa only [Complex.sub_im,abs_sub_comm] using Complex.abs_im_le_norm (w-w0)
    have h2 : |w.im| ≤‖(t:ℂ)-w‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using
        Complex.abs_im_le_norm ((t:ℂ)-w)
    have h3 : |w0.im| ≤ |w0.im-w.im| +|w.im| := by
      simpa only [sub_add_cancel] using abs_add_le (w0.im-w.im) w.im
    have h4 : |w0.im| /2≤‖(t:ℂ)-w‖ := by linarith
    calc
      _ = ‖((t:ℂ)-w)+(w-w0)‖ := by congr 1;ring
      _ ≤ ‖(t:ℂ)-w‖+‖w-w0‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hne {w : ℂ} (hw : w∈ball w0 (|w0.im| /2)) (t : ℝ) : (t:ℂ)-w≠0 := by
    intro heq
    have h := hnear hw t
    rw [heq,norm_zero,mul_zero] at h
    have heq0 := congrArg Complex.im (norm_le_zero_iff.mp h)
    simp only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] at heq0
    exact hw0 heq0
  refine (hasDerivAt_integral_of_dominated_of_differentiableOn
    (U:=ball w0 (|w0.im| /2)) (bound:=fun t : ℝ => 2*‖f t/((t:ℂ)-w0)‖)
    isOpen_ball (mem_ball_self hpos)
    (fun w _ => hf.aestronglyMeasurable.div₀
      (by fun_prop : Measurable (fun t : ℝ => (t:ℂ)-w)).aestronglyMeasurable)
    (Eventually.of_forall (fun t w hw => ?_))
    ((integrable_div_ofReal_sub hf hw0).norm.const_mul 2)
    (Eventually.of_forall (fun t => ?_))).differentiableAt.differentiableWithinAt
  · rw [Pi.div_apply,norm_div,norm_div,div_eq_inv_mul,div_eq_inv_mul,←mul_assoc]
    gcongr
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hne hw t)),mul_right_comm,
      ←div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (hne (mem_ball_self hpos) t))]
    linarith [hnear hw t]
  · exact fun w hw => ((differentiableAt_const _).div
      ((differentiableAt_const _).sub differentiableAt_id) (hne hw t)).differentiableWithinAt

#print axioms norm_L1_cauchy_integral_le
#print axioms differentiableOn_L1_cauchy_integral

end Cantor.InverseSpectral.DirectCauchy
