module

public import Cantor.InverseSpectral.InfiniteAbel.CharacterConvergence

/-! # Uniform convergence of genuine prefix Abel character coordinates

The diagonal winding converges uniformly on its entire circle. The real
off-diagonal Banach sum converges uniformly on the whole divisor product.
The ordinary quotient norm and triangle inequality combine them, giving
actual uniform convergence of each complete character coordinate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

theorem tendstoUniformly_character_coordinate (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (F : ℕ → ℕ → ℂ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hF : ∀ n k, Continuous (F n k)) (hc : ∀ k, Continuous (omega k))
    (heF : ∀ n k j, j ≠ k → F n k (b j : ℂ) = F n k (a j : ℂ))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ)) (k : ℕ)
    (hgap : TendstoUniformlyOn (fun n => F n k) (omega k) atTop
      (Complex.ofReal '' Icc (a k) (b k)))
    (hseries : Tendsto (fun n => offDiagonalSeries a b (F n) (hF n) (heF n) k) atTop
      (𝓝 (offDiagonalSeries a b omega hc he k))) :
    TendstoUniformly (fun n theta => coordinateCharacterMap a b (F n) (hF n) (heF n) theta k)
      (fun theta => coordinateCharacterMap a b omega hc he theta k) atTop := by
  have hdiag := tendstoUniformly_gapCircleContribution (hab k) (fun n => F n k) (omega k) 1 hgap
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  have hd := Metric.tendstoUniformly_iff.mp hdiag (epsilon/2) (half_pos hepsilon)
  have hs := Metric.tendsto_nhds.mp hseries (epsilon/2) (half_pos hepsilon)
  filter_upwards [hd, hs] with n hn hnS theta
  let sn := offDiagonalSeries a b (F n) (hF n) (heF n) k
  let s := offDiagonalSeries a b omega hc he k
  have hreal : |s theta-sn theta| ≤ dist sn s := by
    rw [abs_sub_comm, dist_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (sn-s) theta
  have hcircle : dist (s theta : AddCircle (1 : ℝ)) (sn theta : AddCircle (1 : ℝ)) < epsilon/2 :=
    lt_of_le_of_lt (le_trans (character_dist_coe_le _ _) hreal) hnS
  change dist (gapCircleContribution (a k) (b k) (fun x => omega k (x : ℂ)) 1 (theta k) +
      (s theta : AddCircle (1 : ℝ)))
    (gapCircleContribution (a k) (b k) (fun x => F n k (x : ℂ)) 1 (theta k) +
      (sn theta : AddCircle (1 : ℝ))) < epsilon
  exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [hn (theta k)])

variable {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (enum : ℕ ≃ ComplementaryGap E) (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))

def prefixActualAbelMap (n : ℕ) : Divisors ℕ → (ℕ → AddCircle (1 : ℝ)) :=
  coordinateCharacterMap (fun j => (enum j).left) (fun j => (enum j).right)
    (prefixCoordinateFamily enum D labels n)
    (continuous_prefixCoordinateFamily enum D labels n)
    (prefixCoordinateFamily_offDiagonal hmin enum D labels ha hb n)

theorem continuous_prefixActualAbelMap (n : ℕ) :
    Continuous (prefixActualAbelMap hmin enum D labels ha hb n) :=
  continuous_coordinateCharacterMap _ _ _ _ _ (prefixCoordinateFamily_diagonal hmin enum D labels ha hb n)

variable {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)

include hG in
theorem tendstoUniformly_prefixActualAbel_coordinate (k : ℕ) :
    TendstoUniformly (fun n theta => prefixActualAbelMap hmin enum D labels ha hb n theta k)
      (fun theta => actualInfiniteAbelMap hE hmin hU enum D labels ha hb hk hk1 hden theta k) atTop := by
  apply tendstoUniformly_character_coordinate _ _ (fun j => (enum j).left_lt_right.le) _ _ _ _ _ _ k
  · exact tendstoUniformlyOn_prefixHarmonicCoordinate_closed_gap hE hmin hU enum D labels ha hb
      hk hk1 hden k k
  · exact tendsto_prefixAbel_real_series hE hmin hU enum D labels ha hb hk hk1 hden hG k

include hG in
theorem tendsto_prefixActualAbelMap (theta : Divisors ℕ) :
    Tendsto (fun n => prefixActualAbelMap hmin enum D labels ha hb n theta) atTop
      (𝓝 (actualInfiniteAbelMap hE hmin hU enum D labels ha hb hk hk1 hden theta)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  exact (tendstoUniformly_prefixActualAbel_coordinate hE hmin hU enum D labels ha hb hk hk1 hden hG k).tendsto_at theta

#print axioms tendstoUniformly_character_coordinate
#print axioms continuous_prefixActualAbelMap
#print axioms tendstoUniformly_prefixActualAbel_coordinate
#print axioms tendsto_prefixActualAbelMap

end Cantor.InverseSpectral.InfiniteAbel
