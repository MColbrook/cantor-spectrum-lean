module

public import Cantor.InverseSpectral.Realization.AbelianGapPeriod
public import Cantor.InverseSpectral.Realization.FiniteAxisValues
import all Mathlib.Basic.Complex.Basic

/-! # The actual bilinear primitive has constant imaginary part on every spectral band

On a positive band the actual quasimomentum and hyperelliptic branch have
real boundary values. On the negative axis both are purely imaginary.
Their product therefore has zero imaginary part. The proved boundary
derivative transfer and actual FTC give the constant primitive values.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem exp_abelianEdgeAngle_band_im {x : ℝ} (hx : 0≤x)
    (hside : ∀j : Fin N,x<D.left j ∨ D.right j<x) :
    (Complex.exp (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x*I)).im=0 := by
  rw [D.exp_abelianEdgeAngle_eq,ite_eq_right (not_lt.mpr hx),one_mul]
  have hpair (j : Fin N) :
      (if x<D.left j then -I else 1)*(if x<D.right j then -I else 1)=
        ((if x<D.left j then (-1:ℝ) else 1):ℂ) := by
    rcases hside j with hlo|hhi
    · simp [hlo,hlo.trans (D.width_pos j)]
    · have hleft := (D.width_pos j).trans hhi
      simp [not_lt.mpr hleft.le,not_lt.mpr hhi.le]
  simp_rw [hpair]
  have hprod : (∏j : Fin N,if x<D.left j then ((-1:ℝ):ℂ) else 1)=
      (((∏j : Fin N,if x<D.left j then (-1:ℝ) else 1):ℝ):ℂ) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hprod,Complex.ofReal_im]

theorem exp_abelianEdgeAngle_negative_re {x : ℝ} (hx : x<0) :
    (Complex.exp (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x*I)).re=0 := by
  rw [D.exp_abelianEdgeAngle_eq,ite_eq_left hx]
  have hpair (j : Fin N) :
      (if x<D.left j then -I else 1)*(if x<D.right j then -I else 1)=((-1:ℝ):ℂ) := by
    have hlo := hx.trans (D.left_pos j)
    simp [hlo,hlo.trans (D.width_pos j)]
  simp_rw [hpair]
  rw [←Complex.ofReal_prod]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,mul_zero,zero_mul,sub_zero]

theorem abelianBilinearBoundaryIntegrand_band_im (i : ℕ) {x : ℝ} (hx : 0≤x)
    (hside : ∀j : Fin N,x<D.left j ∨ D.right j<x) :
    (D.abelianBilinearBoundaryIntegrand i x).im=0 := by
  have hband : ∀j : Fin N,x∉Ioo (D.left j) (D.right j) := by
    intro j hxj
    rcases hside j with hlo|hhi <;> linarith [hxj.1,hxj.2]
  obtain ⟨r,_,hvalue⟩ := D.finiteBoundary_band_value hx hband
  rw [abelianBilinearBoundaryIntegrand,hvalue,←Complex.ofReal_pow]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    D.exp_abelianEdgeAngle_band_im hx hside]
  ring

theorem abelianBilinearBoundaryIntegrand_negative_im (i : ℕ) {x : ℝ} (hx : x<0) :
    (D.abelianBilinearBoundaryIntegrand i x).im=0 := by
  obtain ⟨r,_,hvalue⟩ := D.finiteBoundary_negative_value hx.le
  rw [abelianBilinearBoundaryIntegrand,hvalue,←Complex.ofReal_pow]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,D.exp_abelianEdgeAngle_negative_re hx]
  ring

theorem hasDerivAt_abelianBilinearBoundary_im (i : ℕ) {x : ℝ}
    (hx : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x) :
    HasDerivAt (fun t : ℝ=>(D.abelianBilinearBoundary i t).im)
      (D.abelianBilinearBoundaryIntegrand i x).im x := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D.hasDerivAt_abelianBilinearBoundary i hx)
  simpa only [Complex.imCLM_apply,Function.comp_def] using! h

theorem hasDerivAt_abelianBilinearBoundary_band_im_zero (i : ℕ) {x : ℝ} (hx : 0<x)
    (hside : ∀j : Fin N,x<D.left j ∨ D.right j<x) :
    HasDerivAt (fun t : ℝ=>(D.abelianBilinearBoundary i t).im) 0 x := by
  have hno : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x := by
    intro u _ heq
    cases u with
    | none => simp only [criticalPrevertex] at heq;linarith
    | some u =>
      have hmem := D.criticalPrevertex_some_mem u.1 u.2
      rw [heq] at hmem
      rcases hside u.1 with hlo|hhi <;> linarith [hmem.1,hmem.2]
  simpa only [D.abelianBilinearBoundaryIntegrand_band_im i hx.le hside] using
    D.hasDerivAt_abelianBilinearBoundary_im i hno

theorem hasDerivAt_abelianBilinearBoundary_negative_im_zero (i : ℕ) {x : ℝ} (hx : x<0) :
    HasDerivAt (fun t : ℝ=>(D.abelianBilinearBoundary i t).im) 0 x := by
  have hno : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x := by
    intro u _ heq
    cases u with
    | none => simp only [criticalPrevertex] at heq;linarith
    | some u =>
      have hpos := (D.left_pos u.1).trans_le (D.criticalPrevertex_some_mem u.1 u.2).1
      rw [heq] at hpos
      linarith
  simpa only [D.abelianBilinearBoundaryIntegrand_negative_im i hx] using
    D.hasDerivAt_abelianBilinearBoundary_im i hno

theorem abelianBilinearBoundary_im_eq_of_band (i : ℕ) {p q : ℝ} (hpq : p≤q)
    (hside : ∀x∈Ioo p q,0<x ∧ ∀j : Fin N,x<D.left j ∨ D.right j<x) :
    (D.abelianBilinearBoundary i q).im=(D.abelianBilinearBoundary i p).im := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (Complex.continuous_im.comp (D.continuous_abelianBilinearBoundary i)).continuousOn
    (fun x hx=>D.hasDerivAt_abelianBilinearBoundary_band_im_zero i (hside x hx).1 (hside x hx).2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(0:ℝ)) volume p q)
  exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero,Function.comp_def] using! hftc.symm)

theorem abelianBilinearBoundary_im_eq_of_negative (i : ℕ) {p q : ℝ} (hpq : p≤q) (hq : q≤0) :
    (D.abelianBilinearBoundary i q).im=(D.abelianBilinearBoundary i p).im := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (Complex.continuous_im.comp (D.continuous_abelianBilinearBoundary i)).continuousOn
    (fun x hx=>D.hasDerivAt_abelianBilinearBoundary_negative_im_zero i (hx.2.trans_le hq))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(0:ℝ)) volume p q)
  exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero,Function.comp_def] using! hftc.symm)

#print axioms exp_abelianEdgeAngle_band_im
#print axioms exp_abelianEdgeAngle_negative_re
#print axioms abelianBilinearBoundaryIntegrand_band_im
#print axioms abelianBilinearBoundaryIntegrand_negative_im
#print axioms hasDerivAt_abelianBilinearBoundary_im
#print axioms hasDerivAt_abelianBilinearBoundary_band_im_zero
#print axioms hasDerivAt_abelianBilinearBoundary_negative_im_zero
#print axioms abelianBilinearBoundary_im_eq_of_band
#print axioms abelianBilinearBoundary_im_eq_of_negative

end Cantor.InverseSpectral.Realization.FiniteGapData
