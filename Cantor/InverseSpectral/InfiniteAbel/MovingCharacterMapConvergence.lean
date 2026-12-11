module

public import Cantor.InverseSpectral.InfiniteAbel.MovingCharacterConvergence

/-! # Genuine uniform convergence of complete moving Abel character coordinates

The diagonal circle winding converges uniformly with its moving physical
endpoints. The actual off-diagonal Banach sum converges in supremum norm.
Their quotient-circle sum therefore converges uniformly over the entire
divisor product, keeping the complete character coordinate and its phase.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology BigOperators BoundedContinuousFunction

theorem tendstoUniformly_moving_character_coordinate
    (a b : ℕ → ℕ → ℝ) (A B : ℕ → ℝ) (F : ℕ → ℕ → ℂ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hF : ∀ n k, Continuous (F n k)) (hc : ∀ k, Continuous (omega k))
    (heF : ∀ n k j, j ≠ k → F n k (b n j : ℂ) = F n k (a n j : ℂ))
    (he : ∀ k j, j ≠ k → omega k (B j : ℂ) = omega k (A j : ℂ))
    (k : ℕ) (ha : Tendsto (fun n => a n k) atTop (𝓝 (A k)))
    (hb : Tendsto (fun n => b n k) atTop (𝓝 (B k)))
    (hconv : TendstoLocallyUniformly (fun n => F n k) (omega k) atTop)
    (hseries : Tendsto (fun n => offDiagonalSeries (a n) (b n) (F n) (hF n) (heF n) k) atTop
      (𝓝 (offDiagonalSeries A B omega hc he k))) :
    TendstoUniformly (fun n theta => coordinateCharacterMap (a n) (b n) (F n) (hF n) (heF n) theta k)
      (fun theta => coordinateCharacterMap A B omega hc he theta k) atTop := by
  have hdiag := tendstoUniformly_moving_gapCharacter (hc k) hconv ha hb 1
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  have hd := Metric.tendstoUniformly_iff.mp hdiag (epsilon/2) (half_pos hepsilon)
  have hs := Metric.tendsto_nhds.mp hseries (epsilon/2) (half_pos hepsilon)
  filter_upwards [hd, hs] with n hn hnS theta
  let sn := offDiagonalSeries (a n) (b n) (F n) (hF n) (heF n) k
  let s := offDiagonalSeries A B omega hc he k
  have hreal : |s theta-sn theta| ≤ dist sn s := by
    rw [abs_sub_comm, dist_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (sn-s) theta
  have hcircle : dist (s theta : AddCircle (1 : ℝ)) (sn theta : AddCircle (1 : ℝ)) < epsilon/2 :=
    lt_of_le_of_lt (le_trans (character_dist_coe_le _ _) hreal) hnS
  change dist (gapCircleContribution (A k) (B k) (fun x => omega k (x : ℂ)) 1 (theta k) +
      (s theta : AddCircle (1 : ℝ)))
    (gapCircleContribution (a n k) (b n k) (fun x => F n k (x : ℂ)) 1 (theta k) +
      (sn theta : AddCircle (1 : ℝ))) < epsilon
  exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [hn (theta k)])

#print axioms tendstoUniformly_moving_character_coordinate

end Cantor.InverseSpectral.InfiniteAbel
