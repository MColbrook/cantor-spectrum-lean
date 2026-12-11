module

public import Cantor.InverseSpectral.Realization.Boundary.EvenImaginaryReflection
public import TauCeti.Analysis.PDE.Harnack.Planar
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # A real-part boundary plateau contains no zero of the imaginary part

Constant real boundary data give a genuine even harmonic Schwarz
reflection of the imaginary part. This reflection is nonnegative. A zero
at an interior real point would force it to vanish on the entire disk by
the canonical strong minimum principle, contradicting strict positivity
in the upper half-plane. No boundary-injectivity hypothesis is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter Metric Set TauCeti UpperHalfPlane InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

theorem im_nonneg_on_closed_of_im_pos {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hpos : ∀ z ∈ upperHalfPlaneSet, 0 < (F z).im) :
    ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (F z).im := by
  intro z hz
  have hzcl : z ∈ closure upperHalfPlaneSet := by
    rwa [Complex.closure_setOfPred_lt_im]
  haveI : NeBot (𝓝[upperHalfPlaneSet] z) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
  have hf : Tendsto F (𝓝[upperHalfPlaneSet] z) (𝓝 (F z)) :=
    ((hFc z hz).mono (by intro w hw; change 0 ≤ w.im; exact le_of_lt (show 0 < w.im from hw))).tendsto
  have him := (Complex.continuous_im.tendsto (F z)).comp hf
  apply le_of_tendsto_of_tendsto tendsto_const_nhds him
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hpos w hw).le

theorem not_real_plateau_at_imaginary_zero {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hpos : ∀ z ∈ upperHalfPlaneSet, 0 < (F z).im)
    {c r u : ℝ} (hr : 0 < r) (hzero : (F (c:ℂ)).im = 0)
    (hline : ∀ t ∈ Ioo (c-r) (c+r), (F (t:ℂ)).re = u) : False := by
  have hs : MapsTo conj (ball (c:ℂ) r) (ball (c:ℂ) r) := by
    intro z hz
    rw [mem_ball,dist_eq_norm] at hz ⊢
    have heq : conj z-(c:ℂ)=conj (z-(c:ℂ)) := by simp
    rwa [heq,Complex.norm_conj]
  have hh : HarmonicOnNhd (evenImaginaryExtension F) (ball (c:ℂ) r) :=
    harmonicOnNhd_evenImaginaryExtension isOpen_ball hs hFc hFd (u:=u) (by
      intro z hz hzim
      have heq : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzim])
      rw [heq]
      apply hline
      have hproj : |z.re-c| ≤ ‖z-(c:ℂ)‖ := by
        simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (z-(c:ℂ))
      have hn : |z.re-c| < r :=
        hproj.trans_lt (by simpa only [mem_ball,dist_eq_norm] using hz)
      exact ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩)
  have hnonneg (z : ℂ) : 0 ≤ evenImaginaryExtension F z :=
    im_nonneg_on_closed_of_im_pos hFc hpos _ (upperFold_im_nonneg z)
  have hczero : evenImaginaryExtension F (c:ℂ) = 0 := by
    simpa only [evenImaginaryExtension,upperFold_of_im_nonneg (by simp : 0 ≤ (c:ℂ).im)] using hzero
  have hall := hh.eqOn_zero_of_nonneg_of_eq_zero (fun z _ => hnonneg z) (mem_ball_self hr) hczero
  let w : ℂ := (c:ℂ)+((r/2:ℝ):ℂ)*I
  have hwim : 0 < w.im := by dsimp [w]; simpa using half_pos hr
  have hwball : w ∈ ball (c:ℂ) r := by
    rw [mem_ball,dist_eq_norm]
    dsimp [w]
    simp only [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one,abs_of_pos (half_pos hr)]
    linarith
  have hvalue : (F w).im = 0 := by
    have h := hall hwball
    simpa only [evenImaginaryExtension,upperFold_of_im_nonneg hwim.le,Pi.zero_apply] using h
  exact (hpos w hwim).ne' hvalue

theorem boundary_plateau_excludes_imaginary_zero {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hpos : ∀ z ∈ upperHalfPlaneSet, 0 < (F z).im)
    {a b u : ℝ} (hline : ∀ t ∈ Ioo a b, (F (t:ℂ)).re = u)
    {x : ℝ} (hx : x ∈ Ioo a b) : (F (x:ℂ)).im ≠ 0 := by
  intro hzero
  let r : ℝ := min (x-a) (b-x)/2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  apply not_real_plateau_at_imaginary_zero hFc hFd hpos hr hzero
  intro t ht
  apply hline
  have hlo := min_le_left (x-a) (b-x)
  have hhi := min_le_right (x-a) (b-x)
  dsimp only [r] at ht
  constructor <;> linarith [ht.1,ht.2]

#print axioms im_nonneg_on_closed_of_im_pos
#print axioms not_real_plateau_at_imaginary_zero
#print axioms boundary_plateau_excludes_imaginary_zero

end Cantor.InverseSpectral.Comb
