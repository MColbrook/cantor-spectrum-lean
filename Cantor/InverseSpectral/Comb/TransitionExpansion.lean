module

public import TauCeti.Analysis.Complex.Pick.Nevanlinna
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
import all Mathlib.Basic.Complex.Basic

/-! # Genuine boundary expansion for normalized Pick transitions

The imaginary part of the actual Nevanlinna integral is nonnegative.
Its linear coefficient therefore bounds the normal derivative at any
real boundary point where the map extends holomorphically with real
value. The canonical real mean value theorem then gives interval
expansion. These are general analytic lemmas; application to the actual
corrected comb transition requires its proved representation and boundary
continuation, rather than assuming a gap-expansion identity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology

theorem nevanlinna_im_ge_linear {F : ℂ → ℂ} {rho : Measure ℝ}
    [IsFiniteMeasure rho] {alpha beta : ℝ}
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      F z = (beta:ℂ)*z + ∫ x, nevanlinnaKernel z x ∂rho + (alpha:ℂ))
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : beta*z.im ≤ (F z).im := by
  have hi := integrable_nevanlinnaKernel hz rho
  have hswap : (∫ x, nevanlinnaKernel z x ∂rho).im =
      ∫ x, (nevanlinnaKernel z x).im ∂rho := by
    simpa using! (Complex.imCLM.integral_comp_comm hi).symm
  have hnonneg : 0 ≤ ∫ x, (nevanlinnaKernel z x).im ∂rho := by
    apply integral_nonneg
    intro x
    change (0:ℝ) ≤ (nevanlinnaKernel z x).im
    rw [nevanlinnaKernel_im]
    exact div_nonneg (mul_nonneg (le_of_lt hz) (by positivity)) (normSq_nonneg _)
  rw [hrep z hz]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, hswap]
  linarith

theorem boundary_deriv_re_ge_of_im_ge {F : ℂ → ℂ} {d : ℂ} {x beta : ℝ}
    (hF : HasDerivAt F d (x:ℂ)) (hx : (F (x:ℂ)).im = 0)
    (hbound : ∀ z ∈ upperHalfPlaneSet, beta*z.im ≤ (F z).im) : beta ≤ d.re := by
  have harg : HasDerivAt (fun t : ℂ => (x:ℂ)+I*t) I 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul I).const_add (x:ℂ)
  have hbase : HasDerivAt F d ((x:ℂ)+I*0) := by simpa using hF
  have hraw := ((hbase.comp (0:ℂ) harg).const_mul (-I)).real_of_complex
  have hpath : HasDerivAt (fun t : ℝ => (F ((x:ℂ)+I*(t:ℂ))).im) d.re 0 := by
    convert hraw using 1
    · funext t
      simp [Complex.mul_re, Complex.mul_im]
    · ring_nf
      simp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hpath.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  simp only [zero_add, Complex.ofReal_zero, mul_zero, add_zero, hx, sub_zero, smul_eq_mul]
  have hz : (x:ℂ)+I*(t:ℂ) ∈ upperHalfPlaneSet := by simpa using ht
  have h := hbound _ hz
  have him : ((x:ℂ)+I*(t:ℂ)).im = t := by simp
  rw [him] at h
  exact (le_inv_mul_iff₀ ht).mpr (by simpa only [mul_comm] using h)

theorem boundary_interval_expansion {F : ℂ → ℂ} {d : ℝ → ℂ} {a b beta : ℝ}
    (hab : a ≤ b)
    (hc : ContinuousOn (fun x : ℝ => (F (x:ℂ)).re) (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (d x) (x:ℂ))
    (hreal : ∀ x ∈ Ioo a b, (F (x:ℂ)).im = 0)
    (hbound : ∀ z ∈ upperHalfPlaneSet, beta*z.im ≤ (F z).im) :
    beta*(b-a) ≤ (F (b:ℂ)).re - (F (a:ℂ)).re := by
  have hder (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t : ℝ => (F (t:ℂ)).re) (d x).re x :=
    (hd x hx).real_of_complex
  have hm := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc
    (fun x hx => (hder x (by simpa only [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
    (C := beta) (fun x hx => by
      have hx' : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
      rw [(hder x hx').deriv]
      exact boundary_deriv_re_ge_of_im_ge (hd x hx') (hreal x hx') hbound)
  exact hm a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab

#print axioms nevanlinna_im_ge_linear
#print axioms boundary_deriv_re_ge_of_im_ge
#print axioms boundary_interval_expansion

end Cantor.InverseSpectral.Comb
