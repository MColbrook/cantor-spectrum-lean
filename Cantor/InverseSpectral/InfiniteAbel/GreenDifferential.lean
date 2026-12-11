module

public import Cantor.InverseSpectral.InfiniteAbel.CircleLaplacian
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The genuine holomorphic differential of minus a Green potential

The globally defined complex differential is the actual complex partial
of the harmonic potential. Every local holomorphic logarithm with real
part minus that potential has this derivative. This is a derivative
identity, without an assumed analytic-continuation or period premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti
open scoped Topology

theorem complexGreenDifferential_eq_neg_partial {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) :
    complexGreenDifferential u z = -(fderiv ℝ u z 1-I*fderiv ℝ u z I) := by
  have hcomp : HasFDerivAt (fun w => (u w : ℂ)) (ofRealCLM.comp (fderiv ℝ u z)) z := by
    convert! ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt using 1
  simp only [complexGreenDifferential,wirtingerDeriv_apply,hcomp.fderiv,
    ContinuousLinearMap.comp_apply,ofRealCLM_apply,smul_eq_mul,mul_one]
  ring

theorem differentiableAt_complexGreenDifferential {u : ℂ → ℝ} {z : ℂ}
    (hu : HarmonicAt u z) : DifferentiableAt ℂ (complexGreenDifferential u) z := by
  have heq : complexGreenDifferential u =ᶠ[𝓝 z] (fun w => -(fderiv ℝ u w 1-I*fderiv ℝ u w I)) :=
    hu.eventually.mono (fun w hw => complexGreenDifferential_eq_neg_partial (hw.1.differentiableAt two_ne_zero))
  exact (HarmonicAt.differentiableAt_complex_partial hu).neg.congr_of_eventuallyEq heq

theorem analyticOnNhd_complexGreenDifferential {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : HarmonicOnNhd u U) :
    AnalyticOnNhd ℂ (complexGreenDifferential u) U :=
  (show DifferentiableOn ℂ (complexGreenDifferential u) U from
    fun z hz => (differentiableAt_complexGreenDifferential (hu z hz)).differentiableWithinAt).analyticOnNhd hU

theorem deriv_eq_complexGreenDifferential_of_re_eq {L : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hre : (fun w => (L w).re)=ᶠ[𝓝 z] (fun w => -u w)) :
    deriv L z=complexGreenDifferential u z := by
  have hreal := reCLM.hasFDerivAt.comp z (hL.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  let B : ℂ →L[ℝ] ℝ := reCLM.comp
    ((ContinuousLinearMap.toSpanSingleton ℂ (deriv L z)).restrictScalars ℝ)
  have hneg : HasFDerivAt (fun w => -u w) B z := hreal.congr_of_eventuallyEq hre.symm
  have hfun : (-(fun w => -u w))=u := by
    funext w
    exact neg_neg (u w)
  have hu : HasFDerivAt u (-B) z := by
    have hnn := hneg.neg
    rw [hfun] at hnn
    exact hnn
  rw [complexGreenDifferential_eq_neg_partial hu.differentiableAt,hu.fderiv]
  apply Complex.ext <;> simp [B]

theorem re_complexGreenDifferential_mul {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (v : ℂ) :
    (complexGreenDifferential u z*v).re = -fderiv ℝ u z v := by
  rw [complexGreenDifferential_eq_neg_partial hu]
  have hv : v=v.re • (1 : ℂ)+v.im • I := by simp
  conv_rhs => rw [hv,map_add,map_smul,map_smul]
  simp only [neg_re,mul_re,sub_re,neg_im,sub_im,add_im,mul_im,ofReal_re,ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,mul_zero,sub_zero,zero_sub,smul_eq_mul]
  ring

#print axioms complexGreenDifferential_eq_neg_partial
#print axioms differentiableAt_complexGreenDifferential
#print axioms analyticOnNhd_complexGreenDifferential
#print axioms deriv_eq_complexGreenDifferential_of_re_eq
#print axioms re_complexGreenDifferential_mul

end Cantor.InverseSpectral.InfiniteAbel
