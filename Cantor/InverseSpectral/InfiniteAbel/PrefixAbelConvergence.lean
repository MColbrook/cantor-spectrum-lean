module

public import Cantor.InverseSpectral.InfiniteAbel.InfiniteAbelMap
public import Cantor.InverseSpectral.InfiniteAbel.AbelSeriesConvergence
public import Cantor.InverseSpectral.InfiniteAbel.CoordinateCompactConvergence

/-! # Uniform convergence of the actual finite-prefix real Abel series

For fixed output coordinate k, stage n is the genuine finite prefix with
n+k+1 retained gaps. Its harmonic functions, endpoint values and common
summable tails have already been proved from the original data. Canonical
Banach-space Tannery now proves convergence in the supremum norm over the
entire product divisor torus. This is stronger than pointwise convergence
of a series at one divisor; no inverse convergence is inferred.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

def prefixCoordinateFamily {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n) (n k : ℕ) : ℂ → ℝ :=
  prefixHarmonicCoordinate enum D labels k n

theorem continuous_prefixCoordinateFamily {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n) (n k : ℕ) :
    Continuous (prefixCoordinateFamily enum D labels n k) :=
  continuous_prefixHarmonicCoordinate enum D labels k n

variable {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (enum : ℕ ≃ ComplementaryGap E) (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))

include ha hb hmin in
theorem prefixCoordinateFamily_offDiagonal (n k j : ℕ) (hj : j ≠ k) :
    prefixCoordinateFamily enum D labels n k ((enum j).right : ℂ) =
      prefixCoordinateFamily enum D labels n k ((enum j).left : ℂ) :=
  coordinate_offDiagonal_endpoints enum hj
    (fun z hz => prefixHarmonicCoordinate_boundary_value enum D labels ha hb hmin k n hz)

include ha hb hmin in
theorem prefixCoordinateFamily_diagonal (n k : ℕ) :
    prefixCoordinateFamily enum D labels n k ((enum k).right : ℂ) -
      prefixCoordinateFamily enum D labels n k ((enum k).left : ℂ) = 1 :=
  coordinate_diagonal_jump enum k
    (fun z hz => prefixHarmonicCoordinate_boundary_value enum D labels ha hb hmin k n hz)

variable {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)

include hG in
theorem tendsto_prefixAbel_real_series (k : ℕ) :
    Tendsto (fun n => offDiagonalSeries (fun j => (enum j).left) (fun j => (enum j).right)
      (prefixCoordinateFamily enum D labels n)
      (continuous_prefixCoordinateFamily enum D labels n)
      (prefixCoordinateFamily_offDiagonal hmin enum D labels ha hb n) k) atTop
      (𝓝 (offDiagonalSeries (fun j => (enum j).left) (fun j => (enum j).right)
        (infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
        (continuous_infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
        (infiniteCoordinateFamily_offDiagonal hE hmin hU enum D labels ha hb hk hk1 hden) k)) := by
  obtain ⟨B, hBs, hB, hbound, _⟩ := exists_summable_uniform_coordinate_gap_bound enum D labels ha hb hG
    hE hmin hU hk hk1 hden k
  apply tendsto_offDiagonalSeries _ _ (fun j => (enum j).left_lt_right.le) _ _ _ _ _ _ k B hBs hB
  · intro n j hj x hx
    change |prefixHarmonicCoordinate enum D labels k n (x : ℂ) -
      prefixHarmonicCoordinate enum D labels k n ((enum j).left : ℂ)| ≤ B j
    rw [prefixHarmonicCoordinate_boundary_value enum D labels ha hb hmin k n
      (z := ((enum j).left : ℂ)) ⟨by simp, (enum j).left_mem⟩]
    exact hbound n j hj x hx
  · intro j
    exact tendstoUniformlyOn_prefixHarmonicCoordinate_closed_gap hE hmin hU enum D labels ha hb
      hk hk1 hden k j

#print axioms continuous_prefixCoordinateFamily
#print axioms prefixCoordinateFamily_offDiagonal
#print axioms prefixCoordinateFamily_diagonal
#print axioms tendsto_prefixAbel_real_series

end Cantor.InverseSpectral.InfiniteAbel
