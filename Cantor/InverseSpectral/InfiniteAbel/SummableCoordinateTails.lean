module

public import Cantor.InverseSpectral.InfiniteAbel.GapCoordinateDeviation
public import Cantor.InverseSpectral.Realization.Boundary.SummableHeights

/-! # Constructed summable tails for the genuine finite and infinite coordinates

Actual critical-root compactness and the proved homogeneous finite-height
budget construct a summable family. The actual Martin separator bounds
every off-diagonal coordinate deviation by that family, uniformly over
all finite prefixes and over whole closed physical gaps. No critical-root
limit, Parreau-Widom condition or Abel convergence estimate is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

theorem exists_summable_uniform_coordinate_gap_bound {E : Set ℝ}
    (enum : ℕ ≃ ComplementaryGap E) (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r))) (k : ℕ) :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ j, 0 ≤ B j) ∧
      (∀ n j : ℕ, j ≠ k → ∀ x ∈ Icc (enum j).left (enum j).right,
        |prefixHarmonicCoordinate enum D labels k n (x : ℂ) -
          if (enum k).right ≤ (enum j).left then 1 else 0| ≤ B j) ∧
      (∀ j : ℕ, j ≠ k → ∀ x ∈ Icc (enum j).left (enum j).right,
        |infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden k (x : ℂ) -
          if (enum k).right ≤ (enum j).left then 1 else 0| ≤ B j) := by
  obtain ⟨c, hc, s, hs, hroot⟩ := exists_criticalRoot_subsequence D labels
    (fun j => (enum j).left) (fun j => (enum j).right)
    (fun j => (enum j).left_lt_right.le) ha hb
  have hsum := (summable_actual_limiting_slit_heights enum D labels ha hb hE hmin hU
    hk hk1 hden hG hs hroot).1
  obtain ⟨C, hC, hbound⟩ := exists_uniform_prefix_gap_martin_bound enum D labels ha hb hG
    hE hmin hU hk hk1 hden k
  let B : ℕ → ℝ := fun j => C * infiniteMartin D (c j : ℂ)
  have hbnd : ∀ n j : ℕ, j ≠ k → ∀ x ∈ Icc (enum j).left (enum j).right,
      |prefixHarmonicCoordinate enum D labels k n (x : ℂ) -
        if (enum k).right ≤ (enum j).left then 1 else 0| ≤ B j := by
    intro n j hj x hx
    exact (hbound n j hj x hx).trans (mul_le_mul_of_nonneg_left
      (infiniteMartin_gap_le_criticalLimit enum D labels ha hb hG hE hmin hU
        hk hk1 hden hs hroot j hx) hC.le)
  refine ⟨B, hsum.mul_left C, fun j => mul_nonneg hC.le (infiniteMartin_nonneg D hG _), hbnd, ?_⟩
  intro j hj x hx
  exact le_of_tendsto ((tendsto_prefixHarmonicCoordinate_pointwise hE hmin hU enum D labels ha hb
    hk hk1 hden k (x : ℂ)).sub_const (if (enum k).right ≤ (enum j).left then 1 else 0)).abs
    (Eventually.of_forall (fun n => hbnd n j hj x hx))

#print axioms exists_summable_uniform_coordinate_gap_bound

end Cantor.InverseSpectral.InfiniteAbel
