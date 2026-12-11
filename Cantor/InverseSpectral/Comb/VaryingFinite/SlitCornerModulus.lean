module

public import Cantor.InverseSpectral.Comb.VaryingFinite.SlitInverseExtension
public import Cantor.InverseSpectral.Comb.VaryingFinite.QuarterApproach
public import Cantor.InverseSpectral.Comb.CorrectedTransition.TwoSidedInverse

/-! # Exact physical endpoint moduli at both actual slit corners

The corner values constructed by reflection are identified with the
actual left and right physical endpoints using the genuine one-sided
ordinary inverse. The quadratic inverse estimates therefore control the
physical endpoints themselves, not unspecified boundary cluster points.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N) (j : Fin N) {G S R : ℝ}

theorem actual_left_corner_inverse_modulus
    (hG : (∑ k : Fin N, (D.right k-D.left k)) ≤ G)
    (hS : D.pickSupportRadius ≤ S) (hR : 0 < R)
    (hbase : R < D.finiteSlitBase j) (hheight : R < D.finiteSlitHeight j)
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    ∀ z ∈ openQuarterDisk R,
      ‖invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet (D.slitLeftCornerTarget j z)-(D.left j:ℂ)‖ ≤
        (2*(S+1+D.finiteSlitBase j+R+G/2)^2/(R^2))*‖z‖^2 := by
  obtain ⟨F,hFc,hFd,hEq,hreal,hbound⟩ :=
    D.exists_actual_left_corner_inverse_extension j hG hS hR hbase hheight hsep
  obtain ⟨g,V,hgd,hV,hgb,hge,hmod,hlim⟩ := exists_quarter_corner_extension hR hFc hFd hreal hbound
  have haxis (t : ℝ) (ht : 0 < t) (htR : t < R) :
      F ((t:ℂ)*I) = (D.realBoundaryInverse (D.finiteSlitBase j-t):ℂ) := by
    have hpoint : (t:ℂ)*I ∈ closedQuarterPunctured R := ⟨by simpa [abs_of_pos ht] using htR,
      by simp,by simpa using ht.le,mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') I_ne_zero⟩
    have hpositive : 0 < D.finiteSlitBase j-t := by linarith
    have hnot := D.ordinary_of_close_to_isolated_base j hsep
      (v:=D.finiteSlitBase j-t) (by linarith)
      (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos ht];exact htR)
    apply quarter_axis_extension_value hFc hEq hpoint
    apply tendsto_comp_from_within (show Continuous (D.slitLeftCornerTarget j) by unfold slitLeftCornerTarget;fun_prop)
      (D.slitLeftCornerTarget_mapsTo j hbase hsep)
    have heq : D.slitLeftCornerTarget j ((t:ℂ)*I) = ((D.finiteSlitBase j-t:ℝ):ℂ) := by
      apply Complex.ext <;> simp [slitLeftCornerTarget,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
    rw [heq]
    exact D.tendsto_inverse_ordinary_real hpositive hnot
  have hleft : Tendsto (fun t : ℝ => (D.realBoundaryInverse (D.finiteSlitBase j-t):ℂ))
      (𝓝[>] 0) (𝓝 (D.left j:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((D.tendsto_realBoundaryInverse_left j).comp (tendsto_sub_positive_left _))
  have hFleft : Tendsto (fun t : ℝ => F ((t:ℂ)*I)) (𝓝[>] 0) (𝓝 (D.left j:ℂ)) := by
    apply hleft.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hR)] with t ht htR
    exact (haxis t ht htR).symm
  have hVleft : V = (D.left j:ℂ) :=
    tendsto_nhds_unique (hlim.comp (tendsto_imaginary_positive_quarter_corner hR)) hFleft
  intro z hz
  have hzc : z ∈ closedQuarterPunctured R := ⟨hz.1,hz.2.1.le,hz.2.2.le,by
    intro h;simpa only [h,Complex.zero_re,lt_self_iff_false] using hz.2.1⟩
  simpa only [hVleft,hEq hz,Function.comp_apply] using hmod z hzc

theorem actual_right_corner_inverse_modulus
    (hG : (∑ k : Fin N, (D.right k-D.left k)) ≤ G)
    (hS : D.pickSupportRadius ≤ S) (hR : 0 < R)
    (hheight : R < D.finiteSlitHeight j)
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    ∀ z ∈ openQuarterDisk R,
      ‖invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet (D.slitRightCornerTarget j z)-(D.right j:ℂ)‖ ≤
        (2*(S+1+D.finiteSlitBase j+R+G/2)^2/(R^2))*‖z‖^2 := by
  obtain ⟨F,hFc,hFd,hEq,hreal,hbound⟩ :=
    D.exists_actual_right_corner_inverse_extension j hG hS hR hheight hsep
  obtain ⟨g,V,hgd,hV,hgb,hge,hmod,hlim⟩ := exists_quarter_corner_extension hR hFc hFd hreal hbound
  have haxis (t : ℝ) (ht : 0 < t) (htR : t < R) :
      F (t:ℂ) = (D.realBoundaryInverse (D.finiteSlitBase j+t):ℂ) := by
    have hpoint : (t:ℂ) ∈ closedQuarterPunctured R := ⟨by simpa [abs_of_pos ht] using htR,
      by simpa using ht.le,by simp,Complex.ofReal_ne_zero.mpr ht.ne'⟩
    have hpositive : 0 < D.finiteSlitBase j+t := add_pos (D.finiteSlitBase_pos j) ht
    have hnot := D.ordinary_of_close_to_isolated_base j hsep
      (v:=D.finiteSlitBase j+t) (by linarith)
      (by rw [add_sub_cancel_left,abs_of_pos ht];exact htR)
    apply quarter_axis_extension_value hFc hEq hpoint
    apply tendsto_comp_from_within (show Continuous (D.slitRightCornerTarget j) by unfold slitRightCornerTarget;fun_prop)
      (D.slitRightCornerTarget_mapsTo j hsep)
    have heq : D.slitRightCornerTarget j (t:ℂ) = ((D.finiteSlitBase j+t:ℝ):ℂ) := by
      simp [slitRightCornerTarget]
    rw [heq]
    exact D.tendsto_inverse_ordinary_real hpositive hnot
  have hright : Tendsto (fun t : ℝ => (D.realBoundaryInverse (D.finiteSlitBase j+t):ℂ))
      (𝓝[>] 0) (𝓝 (D.right j:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((D.tendsto_realBoundaryInverse_right j).comp (tendsto_add_positive_right _))
  have hFright : Tendsto (fun t : ℝ => F (t:ℂ)) (𝓝[>] 0) (𝓝 (D.right j:ℂ)) := by
    apply hright.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hR)] with t ht htR
    exact (haxis t ht htR).symm
  have hVright : V = (D.right j:ℂ) :=
    tendsto_nhds_unique (hlim.comp (tendsto_real_positive_quarter_corner hR)) hFright
  intro z hz
  have hzc : z ∈ closedQuarterPunctured R := ⟨hz.1,hz.2.1.le,hz.2.2.le,by
    intro h;simpa only [h,Complex.zero_re,lt_self_iff_false] using hz.2.1⟩
  simpa only [hVright,hEq hz,Function.comp_apply] using hmod z hzc

#print axioms actual_left_corner_inverse_modulus
#print axioms actual_right_corner_inverse_modulus

end Cantor.InverseSpectral.Realization.FiniteGapData
