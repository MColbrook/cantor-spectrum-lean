module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.Analysis.Complex.Norm

/-! # The actual Cauchy transform is controlled above a charge-free gap

The resolvent identity and positivity of its imaginary kernel compare
every height between zero and the gap distance with the top point. The
real-gap case is included. All integrals are genuine finite-measure
resolvent integrals; the needed real-slice integrability is derived.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti

theorem norm_resolvent_gap_vertical_difference {c d y t : ℝ}
    (hd : 0<d) (hsep : d≤|t-c|) (hy : 0≤y) (hyd : y≤d) :
    ‖resolvent (R:=ℝ) ((c:ℂ)+(y:ℂ)*I) t-
      resolvent (R:=ℝ) ((c:ℂ)+(d:ℂ)*I) t‖≤
      2*(resolvent (R:=ℝ) ((c:ℂ)+(d:ℂ)*I) t).im := by
  let A : ℂ := (t:ℂ)-((c:ℂ)+(y:ℂ)*I)
  let B : ℂ := (t:ℂ)-((c:ℂ)+(d:ℂ)*I)
  have hA2 : ‖A‖^2=(t-c)^2+y^2 := by
    rw [Complex.sq_norm]
    simp [A,Complex.normSq_apply]
    <;> ring
  have hB2 : ‖B‖^2=(t-c)^2+d^2 := by
    rw [Complex.sq_norm]
    simp [B,Complex.normSq_apply]
    <;> ring
  have hdsq : d^2≤(t-c)^2 := by nlinarith [sq_abs (t-c)]
  have hAn : 0<‖A‖ := by nlinarith [norm_nonneg A,sq_nonneg y,sq_pos_of_pos hd]
  have hBn : 0<‖B‖ := by nlinarith [norm_nonneg B,sq_nonneg (t-c),sq_pos_of_pos hd]
  have hBA : ‖B‖≤2*‖A‖ := by
    nlinarith [norm_nonneg A,norm_nonneg B,sq_nonneg y]
  have hAB : A-B=((d-y:ℝ):ℂ)*I := by
    dsimp only [A,B]
    push_cast
    ring
  have hnAB : ‖A-B‖=d-y := by
    rw [hAB,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one,
      abs_of_nonneg (sub_nonneg.mpr hyd)]
  have hnorm : ‖A⁻¹-B⁻¹‖=(d-y)/(‖A‖*‖B‖) := by
    rw [←dist_eq_norm,dist_inv_inv₀ (norm_pos_iff.mp hAn) (norm_pos_iff.mp hBn),
      dist_eq_norm,hnAB]
  have hIm : (B⁻¹).im=d/‖B‖^2 := by
    rw [Complex.inv_im,Complex.normSq_eq_norm_sq]
    have hbi : B.im= -d := by simp [B]
    rw [hbi,neg_neg]
  have hnum : (d-y)*‖B‖≤2*d*‖A‖ := by
    calc
      (d-y)*‖B‖≤d*‖B‖ := mul_le_mul_of_nonneg_right (by linarith) hBn.le
      _≤d*(2*‖A‖) := mul_le_mul_of_nonneg_left hBA hd.le
      _=2*d*‖A‖ := by ring
  simp only [Complex.resolvent_real_eq_inv]
  change ‖A⁻¹-B⁻¹‖≤2*(B⁻¹).im
  rw [hnorm,hIm,←mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos hAn hBn) (sq_pos_of_pos hBn)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hnum hBn.le]

theorem norm_cauchy_transform_gap_vertical_le (nu : Measure ℝ) [IsFiniteMeasure nu]
    {c d y : ℝ} (hd : 0<d) (hsep : ∀ᵐt∂nu,d≤|t-c|) (hy : 0≤y) (hyd : y≤d) :
    ‖resolventTransform nu ((c:ℂ)+(y:ℂ)*I)‖≤
      3*‖resolventTransform nu ((c:ℂ)+(d:ℂ)*I)‖ := by
  let p : ℂ := (c:ℂ)+(y:ℂ)*I
  let q : ℂ := (c:ℂ)+(d:ℂ)*I
  have hqi : q.im≠0 := by simpa only [q,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using hd.ne'
  have hiq : Integrable (resolvent (R:=ℝ) q) nu := integrable_resolvent_of_im_ne_zero hqi
  have hip : Integrable (resolvent (R:=ℝ) p) nu := by
    apply (integrable_const (d⁻¹:ℝ)).mono' (by fun_prop)
    filter_upwards [hsep] with t ht
    rw [Complex.resolvent_real_eq_inv,norm_inv]
    apply inv_anti₀ hd
    have hreal := Complex.abs_re_le_norm ((t:ℂ)-p)
    exact ht.trans (by simpa only [p,sub_re,ofReal_re,add_re,mul_I_re,ofReal_im,neg_zero,add_zero] using hreal)
  have hdiff : ‖resolventTransform nu p-resolventTransform nu q‖≤
      2*(resolventTransform nu q).im := by
    rw [resolventTransform_apply,resolventTransform_apply,←integral_sub hip hiq]
    have hi := norm_integral_le_of_norm_le (hiq.im.const_mul 2)
      (show ∀ᵐt∂nu,‖resolvent (R:=ℝ) p t-resolvent (R:=ℝ) q t‖≤
        2*(resolvent (R:=ℝ) q t).im from
        hsep.mono (fun t ht => norm_resolvent_gap_vertical_difference hd ht hy hyd))
    have hproj : (∫t,(resolvent (R:=ℝ) q t).im∂nu)=
        (∫t,resolvent (R:=ℝ) q t∂nu).im := by
      simpa only [Complex.imCLM_apply] using! Complex.imCLM.integral_comp_comm hiq
    simpa only [integral_const_mul,RCLike.im_eq_complex_im,hproj] using! hi
  calc
    ‖resolventTransform nu p‖≤‖resolventTransform nu p-resolventTransform nu q‖+
        ‖resolventTransform nu q‖ := norm_le_norm_sub_add _ _
    _≤2*(resolventTransform nu q).im+‖resolventTransform nu q‖ := by linarith [hdiff]
    _≤3*‖resolventTransform nu q‖ := by
      have h := Complex.im_le_norm (resolventTransform nu q)
      linarith

#print axioms norm_resolvent_gap_vertical_difference
#print axioms norm_cauchy_transform_gap_vertical_le

end Cantor.InverseSpectral.DirectCauchy
