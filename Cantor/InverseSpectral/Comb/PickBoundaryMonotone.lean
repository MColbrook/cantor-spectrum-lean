module

public import Cantor.InverseSpectral.Comb.GapResolvent
public import TauCeti.Analysis.Complex.Pick.Boundary

/-! # Actual monotonicity on a real boundary interval of a Pick map

The canonical Nevanlinna theorem supplies a finite positive measure.
Actual zero imaginary boundary data annihilate that measure locally.
Mathlib's support-aware Stieltjes theorem then constructs a holomorphic
continuation through each interior boundary point. The proved normal
derivative argument and the real mean value theorem give monotonicity.
No boundary injectivity, boundary differentiability or measure-null
condition is assumed in the final theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology

def nevanlinnaGapContinuation (rho : Measure ℝ) (beta alpha : ℝ) (z : ℂ) : ℂ :=
  (beta:ℂ)*z + (rho.real univ:ℂ)*z + (1+z^2)*resolventTransform rho z + (alpha:ℂ)

theorem nevanlinnaGapContinuation_eq {F : ℂ → ℂ} {rho : Measure ℝ}
    [IsFiniteMeasure rho] {beta alpha : ℝ}
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      F z = (beta:ℂ)*z + ∫ t, nevanlinnaKernel z t ∂rho + (alpha:ℂ))
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    F z = nevanlinnaGapContinuation rho beta alpha z := by
  rw [hrep z hz, rho.integral_nevanlinnaKernel_eq_add_mul_resolventTransform (ne_of_gt hz)]
  dsimp only [nevanlinnaGapContinuation]
  ring

theorem differentiableAt_nevanlinnaGapContinuation {rho : Measure ℝ}
    [IsFiniteMeasure rho] {beta alpha a b x : ℝ}
    (hnull : rho (Ioo a b) = 0) (hx : x ∈ Ioo a b) :
    DifferentiableAt ℂ (nevanlinnaGapContinuation rho beta alpha) (x:ℂ) := by
  have hr := (hasDerivAt_resolventTransform (μ:=rho) (x:ℂ)
    (complex_not_mem_image_support (not_mem_support_of_null_gap hnull hx))).differentiableAt
  unfold nevanlinnaGapContinuation
  fun_prop

theorem nevanlinnaGapContinuation_boundary_eq {F : ℂ → ℂ} {rho : Measure ℝ}
    [IsFiniteMeasure rho] {beta alpha a b : ℝ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      F z = (beta:ℂ)*z + ∫ t, nevanlinnaKernel z t ∂rho + (alpha:ℂ))
    (hnull : rho (Ioo a b) = 0) {x : ℝ} (hx : x ∈ Ioo a b) :
    F (x:ℂ) = nevanlinnaGapContinuation rho beta alpha (x:ℂ) := by
  have hg := (differentiableAt_nevanlinnaGapContinuation
    (beta:=beta) (alpha:=alpha) hnull hx).continuousAt
  have hf : Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (F (x:ℂ))) :=
    ((hFc (x:ℂ) (by simp)).mono (by
      intro z hz
      change 0 ≤ z.im
      exact le_of_lt (show 0 < z.im from hz))).tendsto
  have hlim : Tendsto (nevanlinnaGapContinuation rho beta alpha)
      (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (nevanlinnaGapContinuation rho beta alpha (x:ℂ))) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique hf
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (nevanlinnaGapContinuation_eq hrep hz).symm

theorem monotoneOn_real_boundary_of_pick {F : ℂ → ℂ} {a b : ℝ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hPick : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (F z).im)
    (hreal : ∀ x ∈ Icc a b, (F (x:ℂ)).im = 0) :
    MonotoneOn (fun x : ℝ => (F (x:ℂ)).re) (Icc a b) := by
  obtain ⟨rho,beta,hrho,hbeta,hrep⟩ :=
    exists_isFiniteMeasure_eq_nevanlinnaKernel_add hFd hPick
  letI : IsFiniteMeasure rho := hrho
  have hcont : ContinuousOn (fun x : ℝ => (F (x:ℂ)).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn (hFc.comp Complex.continuous_ofReal.continuousOn
      (fun x _ => by simp))
  have hlocal (x : ℝ) (hx : x ∈ Ioo a b) :
      ∃ d : ℝ, HasDerivAt (fun t : ℝ => (F (t:ℂ)).re) d x ∧ 0 ≤ d := by
    let c := (a+x)/2
    let e := (x+b)/2
    have hcx : c < x := by dsimp [c]; linarith [hx.1]
    have hxe : x < e := by dsimp [e]; linarith [hx.2]
    have hsub : Icc c e ⊆ Icc a b := by
      intro t ht
      dsimp [c,e] at ht
      constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
    have hnullcc : rho (Icc c e) = 0 :=
      measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hrep (hcx.trans hxe) zero_lt_one
        ((hFc.mono (by intro z hz; exact hz.2.1)).im)
        (fun t ht => hreal t (hsub ht))
    have hnull : rho (Ioo c e) = 0 := measure_mono_null Ioo_subset_Icc_self hnullcc
    let G := nevanlinnaGapContinuation rho beta (F I).re
    have hGd : DifferentiableAt ℂ G (x:ℂ) :=
      differentiableAt_nevanlinnaGapContinuation hnull ⟨hcx,hxe⟩
    have hboundary (t : ℝ) (ht : t ∈ Ioo c e) : F (t:ℂ) = G (t:ℂ) :=
      nevanlinnaGapContinuation_boundary_eq hFc hrep hnull ht
    have hGx : (G (x:ℂ)).im = 0 := by
      rw [← hboundary x ⟨hcx,hxe⟩]
      exact hreal x ⟨hx.1.le,hx.2.le⟩
    have hGpick : ∀ z ∈ upperHalfPlaneSet, (0:ℝ)*z.im ≤ (G z).im := by
      intro z hz
      change (0:ℝ)*z.im ≤ (nevanlinnaGapContinuation rho beta (F I).re z).im
      rw [zero_mul, ← nevanlinnaGapContinuation_eq hrep hz]
      exact hPick z hz
    have hnonneg := boundary_deriv_re_ge_of_im_ge hGd.hasDerivAt hGx hGpick
    refine ⟨(deriv G (x:ℂ)).re,?_,hnonneg⟩
    apply hGd.hasDerivAt.real_of_complex.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hcx,hxe⟩] with t ht
    exact congrArg Complex.re (hboundary t ht)
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
  · intro x hx
    exact ((hlocal x (by simpa only [interior_Icc] using hx)).choose_spec.1).differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨d,hd,hpos⟩ := hlocal x (by simpa only [interior_Icc] using hx)
    rwa [hd.deriv]

#print axioms nevanlinnaGapContinuation_eq
#print axioms differentiableAt_nevanlinnaGapContinuation
#print axioms nevanlinnaGapContinuation_boundary_eq
#print axioms monotoneOn_real_boundary_of_pick

end Cantor.InverseSpectral.Comb
