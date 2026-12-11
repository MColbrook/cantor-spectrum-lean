module

public import Cantor.InverseSpectral.InfiniteAbel.CharacterMap
public import Cantor.InverseSpectral.InfiniteAbel.SummableCoordinateTails

/-! # The constructed continuous infinite Abel map on the genuine divisor torus

The coordinate functions are the unique harmonic solutions already
constructed from the original homogeneous set. The actual Martin-height
proof discharges convergence of every real off-diagonal Banach series.
Thus the character map is continuous, has the genuine origin value zero,
and has a summable uniform tail in each coordinate. This file does not
claim injectivity, surjectivity, a homeomorphism or DCT.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

variable {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (enum : ℕ ≃ ComplementaryGap E) (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))

def infiniteCoordinateFamily (k : ℕ) : ℂ → ℝ :=
  infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden k

theorem continuous_infiniteCoordinateFamily (k : ℕ) :
    Continuous (infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k) :=
  (infiniteHarmonicCoordinate_spec hE hmin hU enum D labels ha hb hk hk1 hden k).1

theorem infiniteCoordinateFamily_trace (k : ℕ) {z : ℂ} (hz : z ∈ realCarrier E) :
    infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k z =
      if (enum k).right ≤ z.re then 1 else 0 :=
  (infiniteHarmonicCoordinate_spec hE hmin hU enum D labels ha hb hk hk1 hden k).2.2.2 z hz

theorem infiniteCoordinateFamily_offDiagonal (k j : ℕ) (hj : j ≠ k) :
    infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k ((enum j).right : ℂ) =
      infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k ((enum j).left : ℂ) :=
  coordinate_offDiagonal_endpoints enum hj
    (fun z hz => infiniteCoordinateFamily_trace hE hmin hU enum D labels ha hb hk hk1 hden k hz)

theorem infiniteCoordinateFamily_diagonal (k : ℕ) :
    infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k ((enum k).right : ℂ) -
      infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k ((enum k).left : ℂ) = 1 :=
  coordinate_diagonal_jump enum k
    (fun z hz => infiniteCoordinateFamily_trace hE hmin hU enum D labels ha hb hk hk1 hden k hz)

def actualInfiniteAbelMap : Divisors ℕ → (ℕ → AddCircle (1 : ℝ)) :=
  coordinateCharacterMap (fun j => (enum j).left) (fun j => (enum j).right)
    (infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
    (continuous_infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
    (infiniteCoordinateFamily_offDiagonal hE hmin hU enum D labels ha hb hk hk1 hden)

theorem continuous_actualInfiniteAbelMap :
    Continuous (actualInfiniteAbelMap hE hmin hU enum D labels ha hb hk hk1 hden) :=
  continuous_coordinateCharacterMap _ _ _ _ _
    (infiniteCoordinateFamily_diagonal hE hmin hU enum D labels ha hb hk hk1 hden)

variable {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)

include hG in
theorem summable_actualInfiniteAbel_terms (k : ℕ) :
    Summable (offDiagonalTerm (fun j => (enum j).left) (fun j => (enum j).right)
      (infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
      (continuous_infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
      (infiniteCoordinateFamily_offDiagonal hE hmin hU enum D labels ha hb hk hk1 hden) k) := by
  obtain ⟨B, hBs, hB, _, hbound⟩ := exists_summable_uniform_coordinate_gap_bound enum D labels ha hb hG
    hE hmin hU hk hk1 hden k
  apply summable_offDiagonalTerm _ _ (fun j => (enum j).left_lt_right.le) _ _ _ k B hBs hB
  intro j hj x hx
  rw [infiniteCoordinateFamily_trace hE hmin hU enum D labels ha hb hk hk1 hden k
    (z := ((enum j).left : ℂ)) ⟨by simp, (enum j).left_mem⟩]
  exact hbound j hj x hx

include hG in
theorem actualInfiniteAbelMap_zero :
    actualInfiniteAbelMap hE hmin hU enum D labels ha hb hk hk1 hden 0 = 0 :=
  coordinateCharacterMap_zero _ _ _ _ _
    (summable_actualInfiniteAbel_terms hE hmin hU enum D labels ha hb hk hk1 hden hG)

include hG in
theorem actualInfiniteAbel_uniform_coordinate_tail (k : ℕ) :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ j, 0 ≤ B j) ∧ ∀ n : ℕ,
      ‖offDiagonalSeries (fun j => (enum j).left) (fun j => (enum j).right)
        (infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
        (continuous_infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
        (infiniteCoordinateFamily_offDiagonal hE hmin hU enum D labels ha hb hk hk1 hden) k -
        ∑ j ∈ Finset.range n, offDiagonalTerm (fun j => (enum j).left) (fun j => (enum j).right)
          (infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
          (continuous_infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
          (infiniteCoordinateFamily_offDiagonal hE hmin hU enum D labels ha hb hk hk1 hden) k j‖ ≤
        ∑' j, B (j+n) := by
  obtain ⟨B, hBs, hB, _, hbound⟩ := exists_summable_uniform_coordinate_gap_bound enum D labels ha hb hG
    hE hmin hU hk hk1 hden k
  refine ⟨B, hBs, hB, fun n => ?_⟩
  apply offDiagonalSeries_uniform_tail _ _ (fun j => (enum j).left_lt_right.le) _ _ _ k B hBs hB
  intro j hj x hx
  rw [infiniteCoordinateFamily_trace hE hmin hU enum D labels ha hb hk hk1 hden k
    (z := ((enum j).left : ℂ)) ⟨by simp, (enum j).left_mem⟩]
  exact hbound j hj x hx

#print axioms continuous_infiniteCoordinateFamily
#print axioms infiniteCoordinateFamily_trace
#print axioms infiniteCoordinateFamily_offDiagonal
#print axioms infiniteCoordinateFamily_diagonal
#print axioms continuous_actualInfiniteAbelMap
#print axioms summable_actualInfiniteAbel_terms
#print axioms actualInfiniteAbelMap_zero
#print axioms actualInfiniteAbel_uniform_coordinate_tail

end Cantor.InverseSpectral.InfiniteAbel
