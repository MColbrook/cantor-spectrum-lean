module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.TranslateMoment

/-! # The literal Cauchy cone supremum has an actual quarter-power moment

The genuine square-root majorant controls every point of the cone.
Taking the actual supremum and the proved half-power moment yields the
quarter-power Cauchy bound. The measure can be singular.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology ENNReal

theorem cauchy_cone_half_le_root_cone (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hnu : nu≠0) (t : ℝ) :
    (nontangentialMaximalFunction 4 3 (resolventTransform nu) t)^(1/2:ℝ)≤
      nontangentialMaximalFunction 4 3 (cauchyRootMajorant nu) t := by
  apply (ENNReal.le_rpow_inv_iff (by norm_num : (0:ℝ)<1/2)).mp
  apply nontangentialMaximalFunction_le_iff.mpr
  intro z hz
  apply (ENNReal.le_rpow_inv_iff (by norm_num : (0:ℝ)<1/2)).mpr
  have hzH : z∈upperHalfPlaneSet := (mem_nontangentialCone.mp hz).1
  have h0 : 0≤cauchyRootMajorant nu z :=
    mul_nonneg (by norm_num) (Complex.sqrt_re_nonneg _)
  have hm := CauchyTransform.norm_rpow_half_le_rotated_sqrt (resolventTransform nu z)
    (Cantor.InverseSpectral.InfiniteAbel.im_resolventTransform_pos_of_upper hnu hzH).le
  have hm' : ‖resolventTransform nu z‖ₑ^(1/2:ℝ)≤ENNReal.ofReal (cauchyRootMajorant nu z) := by
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hm
  exact hm'.trans (by
    rw [←Real.eNorm_of_nonneg h0]
    exact le_nontangentialMaximalFunction (u:=cauchyRootMajorant nu) hz)

theorem finite_cauchy_quarter_cone_moment (nu : Measure ℝ) [IsFiniteMeasure nu] :
    (∫⁻t in Icc (-1:ℝ) 1,
      (nontangentialMaximalFunction 4 3 (resolventTransform nu) t)^(1/4:ℝ))<∞ := by
  by_cases hnu : nu=0
  · have hzero (z : ℂ) : resolventTransform nu z=0 := by
      rw [hnu,resolventTransform_apply]
      simp
    have hmax (t : ℝ) : nontangentialMaximalFunction 4 3 (resolventTransform nu) t=0 := by
      apply le_antisymm ?_ zero_le
      apply nontangentialMaximalFunction_le_iff.mpr
      intro z hz
      simp only [hzero,eNorm_zero,le_refl]
    simp only [hmax,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/4),lintegral_zero]
    exact ENNReal.zero_lt_top
  · apply (lintegral_mono (fun t => ?_)).trans_lt (finite_cauchy_root_half_cone_moment nu hnu)
    have h := ENNReal.rpow_le_rpow (cauchy_cone_half_le_root_cone nu hnu t)
      (by norm_num : (0:ℝ)≤1/2)
    rw [←ENNReal.rpow_mul] at h
    norm_num at h ⊢
    exact h

#print axioms cauchy_cone_half_le_root_cone
#print axioms finite_cauchy_quarter_cone_moment

end Cantor.InverseSpectral.DirectCauchy
