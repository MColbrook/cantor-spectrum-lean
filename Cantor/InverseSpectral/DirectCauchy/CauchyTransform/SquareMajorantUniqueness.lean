module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.HarmonicSquareTrace
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.PickNonzeroTrace
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.VerticalTrace
public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.NontangentialImaginary

/-! # Actual boundary uniqueness from a harmonic square majorant

The harmonic conjugate constructs a bounded holomorphic quotient.
Canonical bounded boundary uniqueness makes its trace nonzero almost
everywhere if the original function is nonzero anywhere. Actual finite
nonzero Pick traces of the denominator transfer the prescribed zero
vertical traces to this quotient. A set of positive Lebesgue measure
therefore forces the function to vanish in the whole upper half-plane.

This reuses the attributed harmonic-square construction and canonical
Tau Ceti boundary uniqueness. No globally single-valued continuation
through the real carrier is required for the original function.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

theorem eq_zero_upper_of_square_majorant_zero_vertical_trace
    {S : Set ℝ} (hS : 0<volume S) {F : ℂ→ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    {H : ℂ→ℝ} (hH : HarmonicOnNhd H upperHalfPlaneSet)
    (hH0 : ∀z∈upperHalfPlaneSet,0≤H z)
    (hmaj : ∀z∈upperHalfPlaneSet,‖F z‖^2≤H z)
    (htrace : ∀ᵐx : ℝ∂volume.restrict S,
      Tendsto (fun y : ℝ=>F ((x : ℂ)+(y : ℂ)*I)) (𝓝[>] 0) (𝓝 0)) :
    ∀z∈upperHalfPlaneSet,F z=0 := by
  intro z0 hz0
  by_contra hnonzero
  obtain ⟨A,hA,hRe⟩ := hH.exists_analyticOnNhd_re_eq_of_isSimplyConnected
    UpperHalfPlane.isOpen_upperHalfPlaneSet
    ((convex_halfSpace_im_gt 0).isSimplyConnected ⟨I,by simp⟩)
  have hden (z : ℂ) (hz : z∈upperHalfPlaneSet) : A z+1≠0 := by
    have hr : 0<(A z+1).re := by simp only [add_re,one_re,hRe hz];linarith [hH0 z hz]
    intro he
    rw [he,zero_re] at hr
    exact lt_irrefl _ hr
  let B : ℂ→ℂ := fun z=>F z/(A z+1)
  have hB : DifferentiableOn ℂ B upperHalfPlaneSet :=
    hF.div (hA.differentiableOn.add_const 1) hden
  have hbound : ∀z∈upperHalfPlaneSet,‖B z‖≤1 :=
    fun z hz=>norm_quotient_le_one_of_square_majorant hH0 hRe hmaj hz
  have hBn := ae_upperHalfPlaneBoundaryFun_ne_zero hB hbound
    ⟨z0,hz0,div_ne_zero hnonzero (hden z0 hz0)⟩
  let P : ℂ→ℂ := fun z=>I*(A z+1)
  have hP : DifferentiableOn ℂ P upperHalfPlaneSet :=
    (hA.differentiableOn.add_const 1).const_mul I
  have hPim : ∀z∈upperHalfPlaneSet,0<(P z).im := by
    intro z hz
    dsimp only [P]
    simp only [mul_im,I_re,I_im,add_re,one_re,zero_mul,one_mul,zero_add,hRe hz]
    linarith [hH0 z hz]
  obtain ⟨p,hpm,hpt⟩ := exists_nonzero_nontangential_trace_of_pick hP hPim
  have hBt := ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hB hbound
  have hfalse : ∀ᵐx : ℝ∂volume.restrict S,False := by
    filter_upwards [htrace,ae_restrict_of_ae hBn,ae_restrict_of_ae hpt,ae_restrict_of_ae hBt]
      with x hFx hBx hPx hBtx
    have hv := upper_vertical_tendsto_cone x zero_lt_one
    have hPV := ((hPx.2 (1+1)).mono_left (upperCone_filter_le_canonical x 1)).comp hv
    have hD : Tendsto (fun y : ℝ=>A ((x : ℂ)+(y : ℂ)*I)+1) (𝓝[>] 0) (𝓝 (-I*p x)) := by
      apply (tendsto_const_nhds.mul hPV).congr'
      exact Eventually.of_forall (fun y=>by dsimp only [P,Function.comp_def];rw [←mul_assoc];simp)
    have hDn : -I*p x≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hPx.1
    have hBV : Tendsto (fun y : ℝ=>B ((x : ℂ)+(y : ℂ)*I)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa only [B,zero_div] using! hFx.div hD hDn
    have hBcanonical := ((hBtx (1+1)).mono_left (upperCone_filter_le_canonical x 1)).comp hv
    exact hBx (tendsto_nhds_unique hBcanonical hBV)
  have hnull : volume S=0 := by
    simpa only [ae_iff,not_false_eq_true,Set.ofPred_true,Measure.restrict_apply_univ] using! hfalse
  exact (ne_of_gt hS) hnull

#print axioms eq_zero_upper_of_square_majorant_zero_vertical_trace

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
