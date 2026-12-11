module

public import Cantor.InverseSpectral.InfiniteAbel.MovingCharacterMapConvergence
public import Cantor.InverseSpectral.InfiniteAbel.MovingRetainedAbelConvergence
public import Cantor.InverseSpectral.InfiniteAbel.ExtendedFiniteCompatibility

/-! # Actual moving retained-height finite Abel maps converge to the original map

All harmonic-coordinate, two-sheet, summable-tail and finite-label
compatibility steps are proved. The conclusion is uniform convergence of
each complete character coordinate over the entire divisor torus. Its
remaining inputs are concrete actual corrected endpoint/Martin limits and
exact retained summable heights, which must be supplied by the fixed-comb
construction. No injectivity or inverse-modulus conclusion is asserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

def extendedFiniteAbelMap {N : ℕ → ℕ} (K : ∀ n, FiniteGapData (N n))
    (perms : ∀ n, Fin (N n) ≃ Fin (N n)) (n : ℕ) : Divisors ℕ → (ℕ → AddCircle (1 : ℝ)) :=
  coordinateCharacterMap (extendedFiniteLeft K perms n) (extendedFiniteRight K perms n)
    (extendedFiniteCoordinate K perms n) (continuous_extendedFiniteCoordinate K perms n)
    (extendedFiniteCoordinate_offDiagonal K perms n)

theorem extendedFiniteAbelMap_eq_intrinsic {N : ℕ → ℕ} (K : ∀ n, FiniteGapData (N n))
    (perms : ∀ n, Fin (N n) ≃ Fin (N n)) (n k : ℕ) (hk : k < N n) (theta : Divisors ℕ) :
    extendedFiniteAbelMap K perms n theta k =
      (K n).finiteIntrinsicAbelMap (fun i => theta (((perms n).symm i).val)) (perms n ⟨k, hk⟩) :=
  extendedFinite_character_eq_intrinsic K perms n k hk theta

theorem tendstoUniformly_moving_retained_abel_coordinate {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ ≃ ComplementaryGap E) (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)
    {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hNpos : ∀ n, 0 < N n)
    (K : ∀ n, FiniteGapData (N n)) (perms : ∀ n, Fin (N n) ≃ Fin (N n))
    (hleft : ∀ j, Tendsto (fun n => extendedFiniteLeft K perms n j) atTop (𝓝 (enum j).left))
    (hright : ∀ j, Tendsto (fun n => extendedFiniteRight K perms n j) atTop (𝓝 (enum j).right))
    (hMconv : TendstoLocallyUniformly (fun n => (K n).finiteMartin) (infiniteMartin D) atTop)
    (height : ℕ → ℝ) (hs : Summable height) (hh : ∀ j, 0 ≤ height j)
    (hheight : ∀ n (j : Fin (N n)), (K n).finiteSlitHeight (perms n j) = height j.val) (k : ℕ) :
    TendstoUniformly (fun n theta => extendedFiniteAbelMap K perms n theta k)
      (fun theta => actualInfiniteAbelMap hE hmin hU enum D labels ha hb hk hk1 hden theta k) atTop := by
  apply tendstoUniformly_moving_character_coordinate _ _ _ _ _ _ _ _ _ _ k (hleft k) (hright k)
    (tendstoLocallyUniformly_extendedFiniteCoordinate hE hmin hU enum D labels ha hb hG hk hk1 hden
      hN hNpos K perms hleft hright hMconv k)
  exact tendsto_moving_retained_abel_real_series hE hmin hU enum D labels ha hb hG hk hk1 hden
    hN hNpos K perms hleft hright hMconv height hs hh hheight k

#print axioms extendedFiniteAbelMap_eq_intrinsic
#print axioms tendstoUniformly_moving_retained_abel_coordinate

end Cantor.InverseSpectral.InfiniteAbel
