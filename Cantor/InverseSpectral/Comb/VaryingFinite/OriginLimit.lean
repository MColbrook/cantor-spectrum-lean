module

public import Cantor.InverseSpectral.Comb.VaryingFinite.InversePointwise
public import Cantor.InverseSpectral.Comb.VaryingFinite.OriginInverseModulus

/-! # The actual limiting inverse fixes the origin

The genuine finite inverses have a common quadratic origin estimate.
Their proved pointwise convergence passes this estimate to the actual
limit inverse and proves its full approach limit at the comb origin.
No origin-normalization hypothesis on the normal limit is introduced.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators

theorem actual_limit_inverse_origin {N : ℕ}
    (D : ℕ → Realization.FiniteGapData N) (Q : Comb.Data (Fin N))
    {A : ℂ → ℂ} {G S R : ℝ} (hR : 0 < R)
    (hG : ∀ n, (∑ j : Fin N, ((D n).right j-(D n).left j)) ≤ G)
    (hS : ∀ n, (D n).pickSupportRadius ≤ S)
    (hbase : ∀ n j, R < (D n).finiteSlitBase j)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension)
      A atTop upperHalfPlaneSet)
    (hAU : BijOn A upperHalfPlaneSet Q.domain)
    (hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, A z = v) :
    Tendsto (invFunOn A upperHalfPlaneSet) (𝓝[Q.domain] (0:ℂ)) (𝓝 0) := by
  let C : ℝ := 2*(S+1+R+G/2)^2/(R^2)
  have hbound (w : ℂ) (hw : w ∈ Q.domain) (hwn : ‖w‖ < R) :
      ‖invFunOn A upperHalfPlaneSet w‖ ≤ C*‖w‖^2 := by
    apply le_of_tendsto (tendsto_inverse_on_limit_comb D Q hconv hAU hnc hw).norm
    exact Eventually.of_forall (fun n =>
      (D n).exists_actual_origin_inverse_modulus (hG n) (hS n) hR (hbase n) w
        ⟨hwn,hw.1,hw.2.1⟩)
  have hnorm : Tendsto (fun w : ℂ => C*‖w‖^2) (𝓝[Q.domain] (0:ℂ)) (𝓝 0) := by
    have h := ((continuous_norm.tendsto (0:ℂ)).pow 2).const_mul C
    simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      h.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hnorm
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) hR)] with w hw hwn
  exact hbound w hw (by simpa only [Metric.mem_ball,dist_zero_right] using hwn)

#print axioms actual_limit_inverse_origin

end Cantor.InverseSpectral.Comb
