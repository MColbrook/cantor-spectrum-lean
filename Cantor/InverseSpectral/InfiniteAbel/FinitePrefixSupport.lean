module

public import Cantor.InverseSpectral.InfiniteAbel.PrefixAbelConvergence

/-! # The finite-prefix Abel series has literal finite support

Every unretained original gap is filled in the actual finite spectrum.
Its genuine harmonic coordinate is constant there, so its real two-sheet
Abel term is identically zero. The Banach-space infinite sum for the finite
prefix therefore equals its literal finite sum, without a truncation error.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)

include ha hb in
theorem unretained_closed_gap_subset_finiteBands (hmin : IsLeast E 0) {m j : ℕ}
    (hj : m ≤ j) : Icc (enum j).left (enum j).right ⊆ (D m).finiteBands := by
  intro x hx
  rw [mem_labeled_prefix_finiteBands_iff enum D labels ha hb]
  refine ⟨(hmin.2 (enum j).left_mem).trans hx.1, ?_⟩
  intro l hl hxl
  have hne : enum l ≠ enum j := fun h => by have hlj := enum.injective h; omega
  rcases distinct_complementary_gaps_order (enum l) (enum j) hne with hlj | hjl
  · have hxr := hxl.2
    linarith [hx.1]
  · have hxl' := hxl.1
    linarith [hx.2]

include ha hb in
theorem prefixCoordinateFamily_constant_on_unretained_gap (hmin : IsLeast E 0)
    (k n j : ℕ) (hj : n+k+1 ≤ j) {x : ℝ} (hx : x ∈ Icc (enum j).left (enum j).right) :
    prefixCoordinateFamily enum D labels n k (x : ℂ) =
      prefixCoordinateFamily enum D labels n k ((enum j).left : ℂ) := by
  have hbands := unretained_closed_gap_subset_finiteBands enum D labels ha hb hmin hj
  have hvalue (y : ℝ) (hy : y ∈ Icc (enum j).left (enum j).right) :
      prefixCoordinateFamily enum D labels n k (y : ℂ) =
        if (enum k).right ≤ y then 1 else 0 := by
    change (D (n+k+1)).normalizedHarmonicCoordinate (labels (n+k+1) ⟨k, by omega⟩) (y : ℂ) = _
    rw [(D (n+k+1)).normalizedHarmonicCoordinate_spectral_value _ ⟨by simp, hbands hy⟩]
    simp only [hb, ofReal_re]
  rw [hvalue x hx, hvalue (enum j).left ⟨le_rfl, (enum j).left_lt_right.le⟩]
  have hne : enum k ≠ enum j := fun h => by have hkj := enum.injective h; omega
  rcases distinct_complementary_gaps_order (enum k) (enum j) hne with hkj | hjk
  · rw [ite_eq_left hkj, ite_eq_left (hkj.trans hx.1)]
  · have hl : ¬(enum k).right ≤ (enum j).left := by
      linarith [(enum k).left_lt_right, (enum j).left_lt_right]
    have hxr : ¬(enum k).right ≤ x := by linarith [hx.2, (enum k).left_lt_right]
    rw [ite_eq_right hl, ite_eq_right hxr]

include ha hb in
theorem prefix_offDiagonalTerm_eq_zero_of_genus_le (hmin : IsLeast E 0)
    (k n j : ℕ) (hj : n+k+1 ≤ j) :
    offDiagonalTerm (fun l => (enum l).left) (fun l => (enum l).right)
      (prefixCoordinateFamily enum D labels n)
      (continuous_prefixCoordinateFamily enum D labels n)
      (prefixCoordinateFamily_offDiagonal hmin enum D labels ha hb n) k j = 0 := by
  have hjk : j ≠ k := by omega
  have hzero : ∀ x ∈ Icc (enum j).left (enum j).right,
      offDiagonalGapFunction (fun l => (enum l).left) (prefixCoordinateFamily enum D labels n) k j x = 0 := by
    intro x hx
    simp only [offDiagonalGapFunction, ite_eq_right hjk,
      prefixCoordinateFamily_constant_on_unretained_gap enum D labels ha hb hmin k n j hj hx,
      sub_self, zero_div]
  apply BoundedContinuousFunction.ext
  intro theta
  change signedGapArc (enum j).left (enum j).right
    (offDiagonalGapFunction (fun l => (enum l).left) (prefixCoordinateFamily enum D labels n) k j) (theta j) = 0
  apply abs_eq_zero.mp
  apply le_antisymm
  · exact abs_signedGapArc_le (enum j).left_lt_right.le
      (fun x hx => by rw [hzero x hx, abs_zero]) (theta j)
  · exact abs_nonneg _

include ha hb in
theorem prefix_offDiagonalSeries_eq_finite_sum (hmin : IsLeast E 0) (k n : ℕ) :
    offDiagonalSeries (fun l => (enum l).left) (fun l => (enum l).right)
      (prefixCoordinateFamily enum D labels n)
      (continuous_prefixCoordinateFamily enum D labels n)
      (prefixCoordinateFamily_offDiagonal hmin enum D labels ha hb n) k =
    ∑ j ∈ Finset.range (n+k+1), offDiagonalTerm (fun l => (enum l).left) (fun l => (enum l).right)
      (prefixCoordinateFamily enum D labels n)
      (continuous_prefixCoordinateFamily enum D labels n)
      (prefixCoordinateFamily_offDiagonal hmin enum D labels ha hb n) k j := by
  apply tsum_eq_sum
  intro j hj
  exact prefix_offDiagonalTerm_eq_zero_of_genus_le enum D labels ha hb hmin k n j
    (by simpa only [Finset.mem_range, not_lt] using hj)

#print axioms unretained_closed_gap_subset_finiteBands
#print axioms prefixCoordinateFamily_constant_on_unretained_gap
#print axioms prefix_offDiagonalTerm_eq_zero_of_genus_le
#print axioms prefix_offDiagonalSeries_eq_finite_sum

end Cantor.InverseSpectral.InfiniteAbel
