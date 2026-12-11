module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.OpenMapping
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import all Mathlib.Basic.Complex.Basic

/-! # Constructed analytic continuation from a genuine harmonic imaginary part

Mathlib constructs a local harmonic conjugate on the full ball. The
difference from the original upper-half-plane function has zero imaginary
part, hence is constant by Mathlib's open mapping theorem. Adding that
actual constant constructs the matching continuation. No analytic
continuation or boundary value is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane InnerProductSpace Metric
open scoped Topology

theorem exists_analytic_continuation_of_harmonic_imaginary
    {Theta : ℂ→ℂ} (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
    {M : ℂ→ℝ} {x : ℝ} {R : ℝ} (hR : 0<R)
    (hM : HarmonicOnNhd M (ball (x:ℂ) R))
    (hIm : ∀z∈ball (x:ℂ) R∩upperHalfPlaneSet,(Theta z).im=M z) :
    ∃G : ℂ→ℂ, AnalyticOnNhd ℂ G (ball (x:ℂ) R) ∧
      EqOn G Theta (ball (x:ℂ) R∩upperHalfPlaneSet) ∧
      EqOn (fun z => (G z).im) M (ball (x:ℂ) R) := by
  obtain ⟨H,hH,hHre⟩ := hM.exists_analyticOnNhd_ball_re_eq
  let U : Set ℂ := ball (x:ℂ) R∩upperHalfPlaneSet
  let K : ℂ→ℂ := fun z => Theta z-I*H z
  have hUo : IsOpen U := isOpen_ball.inter isOpen_upperHalfPlaneSet
  have hUc : Convex ℝ U := (convex_ball (x:ℂ) R).inter (convex_halfSpace_im_gt 0)
  have hUne : U.Nonempty := by
    refine ⟨(x:ℂ)+(R/2:ℝ)*I,?_,?_⟩
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        norm_I,mul_one,abs_of_pos (half_pos hR)]
      linarith
    · change 0<((x:ℂ)+(R/2:ℝ)*I).im
      simpa using half_pos hR
  have hK : AnalyticOnNhd ℂ K U :=
    ((hTheta.mono inter_subset_right).sub
      ((differentiableOn_const I).mul (hH.differentiableOn.mono inter_subset_left))).analyticOnNhd hUo
  have hKim : ∀z∈U,(K z).im=0 := by
    intro z hz
    dsimp only [K]
    simp only [Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
      hIm z hz,hHre hz.1,sub_self]
  obtain ⟨k,hk⟩ := hK.eq_const_of_im_eq_const hKim hUo ⟨hUne,hUc.isPreconnected⟩
  have hki : k.im=0 := by
    obtain ⟨z,hz⟩ := hUne
    rw [←hk z hz]
    exact hKim z hz
  refine ⟨fun z => I*H z+k,(analyticOnNhd_const.mul hH).add analyticOnNhd_const,?_,?_⟩
  · intro z hz
    have heq := hk z hz
    change I*H z+k=Theta z
    dsimp only [K] at heq
    linear_combination -heq
  · intro z hz
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
      zero_add,hki,add_zero,hHre hz]

#print axioms exists_analytic_continuation_of_harmonic_imaginary

end Cantor.InverseSpectral.Realization.Boundary
