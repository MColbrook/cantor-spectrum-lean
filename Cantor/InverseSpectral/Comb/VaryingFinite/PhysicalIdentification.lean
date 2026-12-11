module

public import Cantor.InverseSpectral.Comb.VaryingFinite.BudgetedOrigin
public import Cantor.InverseSpectral.Comb.VaryingFinite.InteriorGrowth
public import Cantor.InverseSpectral.Comb.InverseOriginUniqueness

/-! # The constructed varying-comb limit is the actual finite spectral map

The physical budget proves the actual inverse-origin limit. An actual
escaping interior sequence and the actual negative-ray limits fix the
two ends and the scale of the conformal comparison. Thus the normal
limit is the genuine zero-normalized physical map of the limiting comb;
no closed-boundary extension of the unknown limit is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Bornology Set Complex Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

theorem spectralPullback_negative_upper_limit {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet) {y : ℝ} (hy : 0 < y) :
    Tendsto (F ∘ spectralPrincipalRoot)
      (𝓝[upperHalfPlaneSet] ((-(y^2):ℝ):ℂ)) (𝓝 (F ((y:ℂ)*I))) := by
  have hr := tendsto_spectralPrincipalRoot_upper_boundary ((-(y^2):ℝ):ℂ)
  rw [closedUpperSpectralRoot_negative_square hy] at hr
  have hw : (y:ℂ)*I ∈ upperHalfPlaneSet := by simpa using hy
  exact (hFd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).continuousAt.tendsto.comp hr

theorem finiteExtension_negative_normalization {N : ℕ} (K : FiniteGapData N) :
    Tendsto (fun y : ℝ => K.finiteQuasimomentumExtension ((-(y^2):ℝ):ℂ)/((y:ℂ)*I))
      atTop (𝓝 1) := by
  have h := tendsto_infinitePickLift_div_imaginary
    (fun w hw => K.norm_finitePickLift_sub_id_le (le_refl (∑j : Fin N, (K.right j-K.left j))) hw)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  have hs : ((y:ℂ)*I)^2 = ((-(y^2):ℝ):ℂ) := by push_cast; ring_nf; simp
  rw [K.finitePickLift_of_re_nonneg (by simp),hs]

theorem actual_varying_limit_eq_finite_map {N : ℕ}
    (D : ℕ → FiniteGapData N) (Q : Comb.Data (Fin N)) (K : FiniteGapData N)
    {F : ℂ → ℂ} {G : ℝ}
    (hG : ∀ n, (∑ j : Fin N, ((D n).right j-(D n).left j)) ≤ G)
    (hposition : ∀ j, Tendsto (fun n => (D n).finiteSlitBase j) atTop (𝓝 (Q.position j)))
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension)
      (F ∘ spectralPrincipalRoot) atTop upperHalfPlaneSet)
    (hAU : BijOn (F ∘ spectralPrincipalRoot) upperHalfPlaneSet Q.domain)
    (hbound : ∀ w ∈ upperHalfPlaneSet, ‖F w-w‖ ≤ G/(2*w.im))
    (hKU : BijOn K.finiteQuasimomentumExtension upperHalfPlaneSet Q.domain) :
    EqOn (F ∘ spectralPrincipalRoot) K.finiteQuasimomentumExtension upperHalfPlaneSet := by
  have hAd : DifferentiableOn ℂ (F ∘ spectralPrincipalRoot) upperHalfPlaneSet :=
    hFd.comp differentiableOn_spectralPrincipalRoot (fun z hz => (spectralPrincipalRoot_re_im_pos hz).2)
  have hnc := spectralPullback_nonconstant_of_pick_bound hbound
  have hi0 := actual_budgeted_limit_inverse_origin D Q hG hposition hconv hAU hnc
  exact Q.negative_normalized_eqOn_of_inverse_origin hAd hAU hi0
    K.continuousOn_finiteQuasimomentumExtension
    (fun z hz => (K.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
    hKU K.finiteQuasimomentumExtension_zero spectralEscapePoint_mem spectralEscapePoint_cobounded
    (spectralPullback_interior_escape hbound)
    (fun y hy => spectralPullback_negative_upper_limit hFd hy)
    (tendsto_infinitePickLift_div_imaginary hbound) (finiteExtension_negative_normalization K)

#print axioms spectralPullback_negative_upper_limit
#print axioms finiteExtension_negative_normalization
#print axioms actual_varying_limit_eq_finite_map

end Cantor.InverseSpectral.Comb
