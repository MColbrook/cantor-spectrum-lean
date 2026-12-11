module

public import Cantor.InverseSpectral.InfiniteAbel.AbelCoordinateSeries

/-! # The actual coordinate-sum character map and its all-lower-endpoint origin

The diagonal circle winding and the real off-diagonal Banach sum define
a continuous map to the product character torus. When the real series
is summable, the origin is proved to map to the actual character origin.
No surjectivity, injectivity, DCT or inverse continuity is assumed here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open scoped Topology BigOperators BoundedContinuousFunction

variable (a b : ℕ → ℝ) (omega : ℕ → ℂ → ℝ)
  (hc : ∀ k, Continuous (omega k))
  (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))

def coordinateCharacterMap (theta : Divisors ℕ) (k : ℕ) : AddCircle (1 : ℝ) :=
  gapCircleContribution (a k) (b k) (fun x => omega k (x : ℂ)) 1 (theta k) +
    (offDiagonalSeries a b omega hc he k theta : AddCircle (1 : ℝ))

theorem continuous_coordinateCharacterMap
    (hdiag : ∀ k, omega k (b k : ℂ) - omega k (a k : ℂ) = 1) :
    Continuous (coordinateCharacterMap a b omega hc he) := by
  apply continuous_pi
  intro k
  change Continuous (fun theta : Divisors ℕ =>
    gapCircleContribution (a k) (b k) (fun x => omega k (x : ℂ)) 1 (theta k) +
      (offDiagonalSeries a b omega hc he k theta : AddCircle (1 : ℝ)))
  have hfirst : Continuous (fun theta : Divisors ℕ =>
      gapCircleContribution (a k) (b k) (fun x => omega k (x : ℂ)) 1 (theta k)) :=
    (continuous_gapCircleContribution (a := a k) (b := b k) (n := (1 : ℤ))
      ((hc k).comp Complex.continuous_ofReal) (by simpa using hdiag k)).comp (continuous_apply k)
  have hsecond : Continuous (fun theta : Divisors ℕ =>
      (offDiagonalSeries a b omega hc he k theta : AddCircle (1 : ℝ))) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (offDiagonalSeries a b omega hc he k).continuous
  convert! hfirst.add hsecond using 1

theorem offDiagonalTerm_zero (k j : ℕ) : offDiagonalTerm a b omega hc he k j 0 = 0 := by
  change signedGapArc (a j) (b j) (offDiagonalGapFunction a omega k j) 0 = 0
  rw [← Real.Angle.coe_zero, signedGapArc_coe
    (show (0 : ℝ) ∈ Ico 0 (2 * Real.pi) from ⟨le_rfl, by positivity⟩)]
  simp only [signedGapPath, ite_eq_left Real.pi_pos.le, realGapNode_zero,
    offDiagonalGapFunction_left]

theorem offDiagonalSeries_zero (k : ℕ)
    (hs : Summable (offDiagonalTerm a b omega hc he k)) :
    offDiagonalSeries a b omega hc he k 0 = 0 := by
  calc
    _ = ∑' j, offDiagonalTerm a b omega hc he k j 0 :=
      (BoundedContinuousFunction.evalCLM ℝ (0 : Divisors ℕ)).map_tsum hs
    _ = 0 := by simp only [offDiagonalTerm_zero, tsum_zero]

theorem coordinateCharacterMap_zero
    (hs : ∀ k, Summable (offDiagonalTerm a b omega hc he k)) :
    coordinateCharacterMap a b omega hc he 0 = 0 := by
  funext k
  simp only [coordinateCharacterMap, Pi.zero_apply, gapCircleContribution_zero,
    offDiagonalSeries_zero a b omega hc he k (hs k), AddCircle.coe_zero, add_zero, zero_add]

#print axioms continuous_coordinateCharacterMap
#print axioms offDiagonalTerm_zero
#print axioms offDiagonalSeries_zero
#print axioms coordinateCharacterMap_zero

end Cantor.InverseSpectral.InfiniteAbel
