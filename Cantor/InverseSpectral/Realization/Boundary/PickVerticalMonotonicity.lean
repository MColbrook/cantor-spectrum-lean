module

public import Cantor.InverseSpectral.FinitePickNormalization
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
import all Mathlib.Basic.Complex.Basic

/-! # Actual vertical monotonicity of the finite spectral Pick lift

Interlacing bounds the argument of the genuine derivative after the free
square-root factor cancels. Its real part is positive in the first
quadrant. Therefore the imaginary part increases vertically. Comparing
with one unit higher and the actual Pick mass bound gives a common bound
that remains finite at the real boundary.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def criticalGapLogSum (z : ℂ) : ℂ :=
  ∑j : Fin N, (Complex.log (z-(D.criticalRoot j : ℂ))-
    (Complex.log (z-(D.left j : ℂ))+Complex.log (z-(D.right j : ℂ)))/2)

theorem criticalGapLogSum_im_mem {z : ℂ} (hz : 0<z.im) :
    (D.criticalGapLogSum z).im∈Ioo (-Real.pi/2) (Real.pi/2) := by
  have hlo : (∑j : Fin N, (z-(D.left j : ℂ)).arg)≤
      ∑j : Fin N, (z-(D.criticalRoot j : ℂ)).arg :=
    Finset.sum_le_sum (fun j _ => (strictMono_arg_sub_real hz).monotone (D.criticalRoot_mem j).1.le)
  have hhi : (∑j : Fin N, (z-(D.criticalRoot j : ℂ)).arg)≤
      ∑j : Fin N, (z-(D.right j : ℂ)).arg :=
    Finset.sum_le_sum (fun j _ => (strictMono_arg_sub_real hz).monotone (D.criticalRoot_mem j).2.le)
  have hgap := D.sum_gap_arguments_lt hz
  simp only [Finset.sum_sub_distrib] at hgap
  have harg : 0<z.arg := by simpa using (arg_sub_real_mem_Ioo hz 0).1
  have him : (D.criticalGapLogSum z).im=∑j : Fin N,
      ((z-(D.criticalRoot j : ℂ)).arg-
        ((z-(D.left j : ℂ)).arg+(z-(D.right j : ℂ)).arg)/2) := by
    simp [criticalGapLogSum,Complex.log_im]
  rw [him]
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  constructor <;> linarith

theorem finitePickLift_deriv_eq_gapExp {w : ℂ} (hwre : 0<w.re) (hwim : 0<w.im) :
    deriv D.finitePickLift w=Complex.exp (D.criticalGapLogSum (w^2)) := by
  have hw : w≠0 := by intro heq; simp [heq] at hwre
  have hw2 : w^2≠0 := pow_ne_zero 2 hw
  have hpow : Complex.exp (-Complex.log (w^2)/2)=w⁻¹ := by
    rw [show -Complex.log (w^2)/2=Complex.log (w^2)*(((-1/2:ℝ):ℂ)) by push_cast; ring,
      ← Complex.cpow_def_of_ne_zero hw2, Cantor.InverseSpectral.sq_cpow_neg_half_of_re_pos hwre]
  rw [(D.hasDerivAt_finitePickLift_of_re_pos hwre hwim).deriv,
    criticalDifferential,criticalDifferentialLog]
  change 2*w*(Complex.exp (-Complex.log (w^2)/2+D.criticalGapLogSum (w^2))/2)=_
  rw [Complex.exp_add,hpow]
  field_simp

theorem finitePickLift_deriv_re_pos {w : ℂ} (hwre : 0<w.re) (hwim : 0<w.im) :
    0<(deriv D.finitePickLift w).re := by
  have hw2 : 0<(w^2).im := by
    simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hwre hwim) (mul_pos hwim hwre)
  rw [D.finitePickLift_deriv_eq_gapExp hwre hwim,Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (by
    simpa only [neg_div] using D.criticalGapLogSum_im_mem hw2))

theorem hasDerivAt_verticalPickImag {x y : ℝ} (hy : 0<y) :
    HasDerivAt (fun t : ℝ => (D.finitePickLift ((x:ℂ)+I*(t:ℂ))).im)
      (deriv D.finitePickLift ((x:ℂ)+I*(y:ℂ))).re y := by
  have hw : (x:ℂ)+I*(y:ℂ)∈upperHalfPlaneSet := by simpa using hy
  have hf := (D.differentiableOn_finitePickLift.differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt
  have harg : HasDerivAt (fun t : ℂ => (x:ℂ)+I*t) I (y:ℂ) := by
    simpa using ((hasDerivAt_id (y:ℂ)).const_mul I).const_add (x:ℂ)
  have hcomp := ((hf.comp (y:ℂ) harg).const_mul (-I)).real_of_complex
  convert hcomp using 1
  · funext t
    simp [Complex.mul_re,Complex.mul_im]
  · ring_nf
    simp

theorem monotoneOn_verticalPickImag {x : ℝ} (hx : 0<x) :
    MonotoneOn (fun y : ℝ => (D.finitePickLift ((x:ℂ)+I*(y:ℂ))).im) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro y hy
    exact (D.hasDerivAt_verticalPickImag hy).continuousAt.continuousWithinAt
  · intro y hy
    exact (D.hasDerivAt_verticalPickImag (interior_subset hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [(D.hasDerivAt_verticalPickImag (interior_subset hy)).deriv]
    exact (D.finitePickLift_deriv_re_pos (by simpa using hx) (by simpa using interior_subset hy)).le

theorem finitePickLift_im_le_uniform {G : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) {w : ℂ}
    (hwre : 0<w.re) (hwim : 0<w.im) :
    (D.finitePickLift w).im≤w.im+1+G/2 := by
  have hG0 : 0≤G := (Finset.sum_nonneg (fun j _ => (sub_pos.mpr (D.width_pos j)).le)).trans hG
  have hstep := D.monotoneOn_verticalPickImag hwre hwim
    (by linarith : 0<w.im+1) (by linarith : w.im≤w.im+1)
  have heq : (w.re:ℂ)+I*(w.im:ℂ)=w := by simpa only [mul_comm] using Complex.re_add_im w
  dsimp only at hstep
  rw [heq] at hstep
  let v : ℂ := (w.re:ℂ)+I*Complex.ofReal (w.im+1)
  have hv : 0<v.im := by dsimp [v]; simp; linarith
  have hnorm := D.norm_finitePickLift_sub_id_le hG hv
  have hdiff : (D.finitePickLift v).im-v.im≤‖D.finitePickLift v-v‖ := by
    simpa only [Complex.sub_im] using (le_abs_self (D.finitePickLift v-v).im).trans
      (Complex.abs_im_le_norm (D.finitePickLift v-v))
  have hquot : G/(2*v.im)≤G/2 := by
    apply (div_le_div_of_nonneg_left hG0 (by norm_num : (0:ℝ)<2))
    dsimp [v]
    simp
    linarith
  have hvim : v.im=w.im+1 := by simp [v]
  change (D.finitePickLift w).im≤(D.finitePickLift v).im at hstep
  linarith

#print axioms criticalGapLogSum_im_mem
#print axioms finitePickLift_deriv_eq_gapExp
#print axioms finitePickLift_deriv_re_pos
#print axioms hasDerivAt_verticalPickImag
#print axioms monotoneOn_verticalPickImag
#print axioms finitePickLift_im_le_uniform

end Cantor.InverseSpectral.Realization.FiniteGapData
