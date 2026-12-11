module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import all Mathlib.Basic.Complex.Basic

/-! # A boundary-to-interior order estimate from an actual Cauchy rectangle

The real part of a holomorphic map is assumed monotone on horizontal
lines, and its imaginary part lies between `Im z` and `Im z + C`.
Cauchy--Goursat on the rectangle of width one then bounds the real part
at height `y` by its boundary value one unit to the left, minus `C*y`.
Only continuity is needed on the real axis.

Proof reuse: Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`,
interval-integral monotonicity, and continuous-linear-map integration.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex MeasureTheory UpperHalfPlane
open scoped Topology Interval

theorem continuous_horizontal_trace {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im}) {y : ℝ} (hy : 0 ≤ y) :
    Continuous (fun t : ℝ => F ((t:ℂ)+(y:ℂ)*I)) := by
  apply hFc.comp_continuous (by fun_prop)
  intro t
  change 0 ≤ ((t:ℂ)+(y:ℂ)*I).im
  simpa using hy

theorem real_rectangle_identity {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in (x-1)..x, (F ((t:ℂ)+(y:ℂ)*I)).re) -
        (∫ t in (x-1)..x, (F (t:ℂ)).re) =
      (∫ s in (0:ℝ)..y, (F (((x-1:ℝ):ℂ)+(s:ℂ)*I)).im) -
        (∫ s in (0:ℝ)..y, (F ((x:ℂ)+(s:ℂ)*I)).im) := by
  have hr : x-1 ≤ x := by linarith
  have hc : ContinuousOn F
      (uIcc (x-1) x ×ℂ uIcc (0:ℝ) y) := by
    apply hFc.mono
    intro z hz
    change 0 ≤ z.im
    have hz' : z.im ∈ uIcc (0:ℝ) y := hz.2
    rw [uIcc_of_le hy] at hz'
    exact hz'.1
  have hd : DifferentiableOn ℂ F (Ioo (x-1) x ×ℂ Ioo (0:ℝ) y) := by
    apply hFd.mono
    intro z hz
    exact hz.2.1
  have hC := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F (((x-1:ℝ):ℂ)) ((x:ℂ)+(y:ℂ)*I)
      (by simpa using! hc) (by
        simpa [min_eq_left hr,max_eq_right hr,min_eq_left hy,max_eq_right hy] using! hd)
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_zero,Complex.add_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,sub_zero,add_zero,
    Complex.add_im,Complex.mul_im,zero_add] at hC
  have hbottom : IntervalIntegrable (fun t : ℝ => F (t:ℂ)) volume (x-1) x := by
    simpa using (continuous_horizontal_trace hFc (y:=0) le_rfl).intervalIntegrable (x-1) x
  have htop : IntervalIntegrable (fun t : ℝ => F ((t:ℂ)+(y:ℂ)*I)) volume (x-1) x :=
    (continuous_horizontal_trace hFc hy).intervalIntegrable (x-1) x
  have hv (u : ℝ) : IntervalIntegrable (fun s : ℝ => F ((u:ℂ)+(s:ℂ)*I)) volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    apply hFc.comp (by fun_prop : Continuous (fun s : ℝ => (u:ℂ)+(s:ℂ)*I)).continuousOn
    intro s hs
    change 0 ≤ ((u:ℂ)+(s:ℂ)*I).im
    simpa using hs.1
  have hB := Complex.reCLM.intervalIntegral_comp_comm hbottom
  have hT := Complex.reCLM.intervalIntegral_comp_comm htop
  have hL := Complex.imCLM.intervalIntegral_comp_comm (hv (x-1))
  have hR := Complex.imCLM.intervalIntegral_comp_comm (hv x)
  simp only [Complex.reCLM_apply] at hB hT
  simp only [Complex.imCLM_apply] at hL hR
  have hreal := congrArg Complex.re hC
  simp only [Complex.sub_re,Complex.add_re,smul_eq_mul,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.zero_re,zero_mul,one_mul] at hreal
  rw [← hB,← hT,← hL,← hR] at hreal
  linarith

theorem real_lower_bound_from_boundary {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet) {C : ℝ}
    (hstrip : ∀z : ℂ, 0 ≤ z.im → z.im ≤ (F z).im ∧ (F z).im ≤ z.im+C)
    (hmono : ∀y : ℝ, 0 ≤ y → Monotone (fun x : ℝ => (F ((x:ℂ)+(y:ℂ)*I)).re))
    (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (F (((x-1:ℝ):ℂ))).re-C*y ≤ (F ((x:ℂ)+(y:ℂ)*I)).re := by
  have hr : x-1 ≤ x := by linarith
  have hbot : Continuous (fun t : ℝ => (F (t:ℂ)).re) := by
    simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul,add_zero] using!
      Complex.continuous_re.comp (continuous_horizontal_trace hFc (y:=0) le_rfl)
  have htop : Continuous (fun t : ℝ => (F ((t:ℂ)+(y:ℂ)*I)).re) := by
    simpa only [Function.comp_def] using! Complex.continuous_re.comp (continuous_horizontal_trace hFc hy)
  have hv (u : ℝ) : ContinuousOn (fun s : ℝ => (F ((u:ℂ)+(s:ℂ)*I)).im) (Icc 0 y) := by
    apply Complex.continuous_im.continuousOn.comp
    · apply hFc.comp (by fun_prop : Continuous (fun s : ℝ => (u:ℂ)+(s:ℂ)*I)).continuousOn
      intro s hs
      change 0 ≤ ((u:ℂ)+(s:ℂ)*I).im
      simpa using hs.1
    · exact fun _ _ => mem_univ _
  have hvi (u : ℝ) : IntervalIntegrable (fun s : ℝ => (F ((u:ℂ)+(s:ℂ)*I)).im) volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hy] using hv u
  have hB := intervalIntegral.integral_mono_on hr
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (F (((x-1:ℝ):ℂ))).re) volume (x-1) x)
    (hbot.intervalIntegrable (x-1) x) (fun t ht => by
      have h := hmono 0 le_rfl ht.1
      simpa using h)
  have hT := intervalIntegral.integral_mono_on hr
    (htop.intervalIntegrable (x-1) x)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (F ((x:ℂ)+(y:ℂ)*I)).re) volume (x-1) x)
    (fun t ht => hmono y hy ht.2)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hB hT
  have hdiff := intervalIntegral.integral_mono_on hy
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -C) volume 0 y)
    ((hvi (x-1)).sub (hvi x)) (fun s hs => by
      have hleft := hstrip (((x-1:ℝ):ℂ)+(s:ℂ)*I) (by simpa using hs.1)
      have hright := hstrip ((x:ℂ)+(s:ℂ)*I) (by simpa using hs.1)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add] at hleft hright
      linarith [hleft.1,hright.2])
  rw [intervalIntegral.integral_sub (hvi (x-1)) (hvi x)] at hdiff
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hdiff
  have hrect := real_rectangle_identity hFc hFd x hy
  nlinarith

#print axioms continuous_horizontal_trace
#print axioms real_rectangle_identity
#print axioms real_lower_bound_from_boundary

end Cantor.InverseSpectral.Comb
