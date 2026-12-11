module

public import Cantor.InverseSpectral.Realization.Boundary.VerticalTraceStrictness
public import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
public import Mathlib.Analysis.Complex.RealDeriv
import all Mathlib.Basic.Complex.Basic

/-! # Genuine nonzero slit-side derivatives from Hopf's lemma

The tangent disk lies strictly in the upper half-plane except for its
touching point. A holomorphic function whose real part avoids the slit
line on the connected upper half-ball lies strictly on one side. The
canonical harmonic Hopf lemma then rules out a zero complex derivative.
No boundary conformality or derivative nondegeneracy is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane Metric InnerProductSpace TauCeti
open scoped Topology

theorem im_pos_of_mem_tangent_closedBall_ne {p r : ℝ} (hr : 0<r) {z : ℂ}
    (hz : z∈closedBall ((p:ℂ)+(r:ℂ)*I) r) (hne : z≠(p:ℂ)) : 0<z.im := by
  have hn := mem_closedBall.mp hz
  rw [dist_eq_norm] at hn
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Complex.sq_norm,Complex.normSq_apply] at hsq
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,
    Complex.sub_im,Complex.add_im,Complex.mul_im,mul_one,zero_add] at hsq
  have hzi : 0≤z.im := by nlinarith [sq_nonneg (z.re-p)]
  apply lt_of_le_of_ne hzi
  intro heq
  have hzr : z.re=p := by nlinarith [sq_nonneg (z.re-p)]
  exact hne (Complex.ext (by simpa only [Complex.ofReal_re] using! hzr)
    (by simpa only [Complex.ofReal_im] using! heq.symm))

theorem deriv_ne_zero_of_re_strict_upper_half_ball {A : ℂ→ℂ} {p R : ℝ}
    (hR : 0<R) (hA : AnalyticOnNhd ℂ A (ball (p:ℂ) R))
    (hpos : ∀z∈ball (p:ℂ) R∩upperHalfPlaneSet,(A (p:ℂ)).re<(A z).re) :
    deriv A (p:ℂ)≠0 := by
  let r : ℝ := R/3
  let y : ℂ := (p:ℂ)+(r:ℂ)*I
  have hr : 0<r := by dsimp [r]; positivity
  have hdist : dist y (p:ℂ)=r := by
    simp only [y,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_I,mul_one,abs_of_pos hr]
  have hsub : closedBall y r⊆ball (p:ℂ) R := by
    intro z hz
    apply mem_ball.mpr
    have hbound : dist z (p:ℂ)≤r+dist y (p:ℂ) := by
      have htri := dist_triangle z y (p:ℂ)
      have hzr := mem_closedBall.mp hz
      linarith
    rw [hdist] at hbound
    have hrr : r+r<R := by dsimp [r]; linarith
    exact hbound.trans_lt hrr
  have hcenter : y+r•(-I)=(p:ℂ) := by
    dsimp only [y]
    rw [Complex.real_smul]
    ring
  have hharm : HarmonicOnNhd (fun z => (A z).re) (ball y r) :=
    fun z hz => (hA z (hsub (ball_subset_closedBall hz))).harmonicAt_re
  have hAc : ContinuousOn (fun z => (A z).re) (closedBall y r) :=
    fun z hz => Complex.continuous_re.continuousAt.comp_continuousWithinAt
      ((hA z (hsub hz)).continuousAt.continuousWithinAt)
  have hder := (hA (p:ℂ) (mem_ball_self hR)).differentiableAt.hasDerivAt
  have hreal := Complex.reCLM.hasFDerivAt.comp (p:ℂ) hder.complexToReal_fderiv
  have hhopf := fderiv_neg_of_harmonicOnNhd_of_gt_closedBall (u:=fun z => (A z).re)
    hr (by simp : ‖(-I:ℂ)‖=1) hAc
    (by rw [hcenter]; exact hreal.differentiableAt) hharm (by
      intro z hz hne
      rw [hcenter] at hne ⊢
      exact hpos z ⟨hsub hz,im_pos_of_mem_tangent_closedBall_ne hr hz hne⟩)
  rw [hcenter] at hhopf
  intro hzero
  have hrealzero : HasFDerivAt (fun z => (A z).re) (0 : ℂ→L[ℝ]ℝ) (p:ℂ) := by
    convert! hreal using 1
    ext z
    simp [hzero]
  rw [hrealzero.fderiv] at hhopf
  have hbad : (0:ℝ)<0 := by simpa only [ContinuousLinearMap.zero_apply] using! hhopf
  exact lt_irrefl 0 hbad

theorem deriv_ne_zero_of_re_avoids_vertical_line {A : ℂ→ℂ} {p R : ℝ}
    (hR : 0<R) (hA : AnalyticOnNhd ℂ A (ball (p:ℂ) R))
    (havoid : ∀z∈ball (p:ℂ) R∩upperHalfPlaneSet,(A z).re≠(A (p:ℂ)).re) :
    deriv A (p:ℂ)≠0 := by
  have hconn : IsPreconnected (ball (p:ℂ) R∩upperHalfPlaneSet) :=
    ((convex_ball (p:ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hcont : ContinuousOn (fun z => (A z).re) (ball (p:ℂ) R∩upperHalfPlaneSet) :=
    fun z hz => Complex.continuous_re.continuousAt.comp_continuousWithinAt
      ((hA z hz.1).continuousAt.continuousWithinAt)
  rcases hconn.mapsTo_Ioi_or_Iio hcont havoid with hpos|hneg
  · exact deriv_ne_zero_of_re_strict_upper_half_ball hR hA hpos
  · have hminus : AnalyticOnNhd ℂ (fun z => -A z) (ball (p:ℂ) R) := hA.neg
    have hpos : ∀z∈ball (p:ℂ) R∩upperHalfPlaneSet,
        (-A (p:ℂ)).re<(-A z).re := by
      intro z hz
      simpa only [Complex.neg_re] using! neg_lt_neg (hneg hz)
    have hne := deriv_ne_zero_of_re_strict_upper_half_ball hR hminus hpos
    intro hzero
    apply hne
    simpa only [hzero,neg_zero] using! ((hA (p:ℂ) (mem_ball_self hR)).differentiableAt.hasDerivAt.neg).deriv

#print axioms im_pos_of_mem_tangent_closedBall_ne
#print axioms deriv_ne_zero_of_re_strict_upper_half_ball
#print axioms deriv_ne_zero_of_re_avoids_vertical_line

end Cantor.InverseSpectral.Realization.Boundary
