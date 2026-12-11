module

public import Cantor.InverseSpectral.Comb.VaryingFinite.SlitCornerModulus
public import Cantor.InverseSpectral.Comb.VaryingFinite.CornerConvergence
public import Cantor.InverseSpectral.Comb.VaryingFinite.MovingInverse

/-! # Actual physical endpoints converge under uniform isolated-corner data

The moving-target Hurwitz theorem proves convergence of the actual
interior inverse values. The actual quadratic corner estimates then
force convergence of the physical endpoints themselves. A following
finite-coordinate lemma discharges all common-radius and support data
from the physical budget and actual coordinate convergence.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology BigOperators

variable {N : ℕ}

def slitCornerTarget (D : FiniteGapData N) (rightSide : Bool) (j : Fin N) : ℂ → ℂ :=
  if rightSide then D.slitRightCornerTarget j else D.slitLeftCornerTarget j

def slitPhysicalEndpoint (D : FiniteGapData N) (rightSide : Bool) (j : Fin N) : ℝ :=
  if rightSide then D.right j else D.left j

theorem actual_corner_inverse_modulus (D : FiniteGapData N) (rightSide : Bool) (j : Fin N)
    {G S R : ℝ} (hG : (∑ k : Fin N, (D.right k-D.left k)) ≤ G)
    (hS : D.pickSupportRadius ≤ S) (hR : 0 < R)
    (hbase : R < D.finiteSlitBase j) (hheight : R < D.finiteSlitHeight j)
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    ∀ z ∈ openQuarterDisk R,
      ‖invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet (D.slitCornerTarget rightSide j z)-
        (D.slitPhysicalEndpoint rightSide j:ℂ)‖ ≤
        (2*(S+1+D.finiteSlitBase j+R+G/2)^2/(R^2))*‖z‖^2 := by
  cases rightSide
  · simpa only [slitCornerTarget,slitPhysicalEndpoint,Bool.false_eq_true,if_false] using
      D.actual_left_corner_inverse_modulus j hG hS hR hbase hheight hsep
  · simpa only [slitCornerTarget,slitPhysicalEndpoint,if_true] using
      D.actual_right_corner_inverse_modulus j hG hS hR hheight hsep

theorem tendsto_physical_endpoint_of_uniform_corner_data
    (D : ℕ → FiniteGapData N) (K : FiniteGapData N) (rightSide : Bool) (j : Fin N)
    {G S R U : ℝ} (hR : 0 < R)
    (hG : ∀ n, (∑ k : Fin N, ((D n).right k-(D n).left k)) ≤ G)
    (hS : ∀ n, (D n).pickSupportRadius ≤ S)
    (hupper : ∀ n, (D n).finiteSlitBase j ≤ U)
    (hbase : ∀ n, R < (D n).finiteSlitBase j)
    (hheight : ∀ n, R < (D n).finiteSlitHeight j)
    (hsep : ∀ n k, k ≠ j → R < |(D n).finiteSlitBase k-(D n).finiteSlitBase j|)
    (hKbase : R < K.finiteSlitBase j) (hKheight : R < K.finiteSlitHeight j)
    (hKsep : ∀ k, k ≠ j → R < |K.finiteSlitBase k-K.finiteSlitBase j|)
    (hposition : Tendsto (fun n => (D n).finiteSlitBase j) atTop (𝓝 (K.finiteSlitBase j)))
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension)
      K.finiteQuasimomentumExtension atTop upperHalfPlaneSet) :
    Tendsto (fun n => (D n).slitPhysicalEndpoint rightSide j) atTop
      (𝓝 (K.slitPhysicalEndpoint rightSide j)) := by
  let f : ℕ → ℂ → ℂ := fun n =>
    invFunOn (D n).finiteQuasimomentumExtension upperHalfPlaneSet ∘ (D n).slitCornerTarget rightSide j
  let F : ℂ → ℂ := invFunOn K.finiteQuasimomentumExtension upperHalfPlaneSet ∘ K.slitCornerTarget rightSide j
  let C : ℝ := 2*(S+1+U+R+G/2)^2/(R^2)
  have hKmap : MapsTo (K.slitCornerTarget rightSide j) (openQuarterDisk R) K.finiteCombData.domain := by
    cases rightSide
    · exact K.slitLeftCornerTarget_mapsTo j hKbase hKsep
    · exact K.slitRightCornerTarget_mapsTo j hKsep
  have hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, K.finiteQuasimomentumExtension z = v := by
    intro v hv
    have hI : I ∈ upperHalfPlaneSet := by simp
    have hII : 2*I ∈ upperHalfPlaneSet := by norm_num
    have heq := K.finiteQuasimomentumExtension_bijOn.injOn hI hII ((hv I hI).trans (hv (2*I) hII).symm)
    have him := congrArg Complex.im heq
    norm_num at him
  have hpoint (z : ℂ) (hz : z ∈ openQuarterDisk R) :
      Tendsto (fun n => f n z) atTop (𝓝 (F z)) := by
    have ht : Tendsto (fun n => (D n).slitCornerTarget rightSide j z) atTop
        (𝓝 (K.slitCornerTarget rightSide j z)) := by
      cases rightSide
      · exact ((Complex.continuous_ofReal.tendsto _).comp hposition).add_const (I*z)
      · exact ((Complex.continuous_ofReal.tendsto _).comp hposition).add_const z
    have hw := hKmap hz
    exact tendsto_moving_inverse_at_limit_image
      (fun n w hw => ((D n).hasDerivAt_finiteQuasimomentumExtension hw).differentiableAt.differentiableWithinAt)
      (fun n => (D n).finiteQuasimomentumExtension_bijOn.injOn) hconv hnc ht
      (K.finiteQuasimomentumExtension_bijOn.surjOn.mapsTo_invFunOn hw)
      (K.finiteQuasimomentumExtension_bijOn.surjOn.rightInvOn_invFunOn hw)
  have hmod (n : ℕ) (z : ℂ) (hz : z ∈ openQuarterDisk R) :
      ‖f n z-((D n).slitPhysicalEndpoint rightSide j:ℂ)‖ ≤ C*‖z‖^2 := by
    have h := (D n).actual_corner_inverse_modulus rightSide j (hG n) (hS n) hR
      (hbase n) (hheight n) (hsep n) z hz
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖z‖)
    apply div_le_div_of_nonneg_right _ (sq_nonneg R)
    have hG0 : 0 ≤ G := (Finset.sum_nonneg
      (fun k _ => (sub_pos.mpr ((D n).width_pos k)).le)).trans (hG n)
    have hS0 : 0 < S := (D n).pickSupportRadius_pos.trans_le (hS n)
    have hb0 : 0 < (D n).finiteSlitBase j := (D n).finiteSlitBase_pos j
    have hlo : 0 ≤ S+1+(D n).finiteSlitBase j+R+G/2 := by positivity
    have hhi : S+1+(D n).finiteSlitBase j+R+G/2 ≤ S+1+U+R+G/2 := by linarith [hupper n]
    change 2*(S+1+(D n).finiteSlitBase j+R+G/2)^2 ≤ 2*(S+1+U+R+G/2)^2
    nlinarith [pow_le_pow_left₀ hlo hhi 2]
  have hKmod := K.actual_corner_inverse_modulus rightSide j
    (le_refl (∑ k : Fin N, (K.right k-K.left k))) (le_refl K.pickSupportRadius)
    hR hKbase hKheight hKsep
  have hresult := tendsto_values_of_common_corner_bounds hR hpoint hmod hKmod
  have hreal := hresult.re
  change Tendsto (fun n => (((D n).slitPhysicalEndpoint rightSide j:ℂ)).re) atTop
    (𝓝 ((K.slitPhysicalEndpoint rightSide j:ℂ).re)) at hreal
  simpa only [Complex.ofReal_re] using hreal

#print axioms actual_corner_inverse_modulus
#print axioms tendsto_physical_endpoint_of_uniform_corner_data

end Cantor.InverseSpectral.Realization.FiniteGapData
