module

public import Cantor.InverseSpectral.InfiniteAbel.ExtendedFiniteCoordinateConvergence
public import Cantor.InverseSpectral.InfiniteAbel.MovingRetainedTailConstruction
public import Cantor.InverseSpectral.InfiniteAbel.InfiniteAbelMap

/-! # Actual moving retained-height Abel sums converge uniformly on the divisor torus

The source functions are the genuine finite harmonic coordinates, with
literal collapsed missing gaps. Endpoint convergence proves moving node
evaluation convergence, and actual Martin convergence gives coordinate
stability and a common separator. Exact retained summable heights prove
the common Banach-tail estimate internally. Canonical Tannery then proves
the whole real Abel sum converges in supremum norm over the entire torus.
Only actual geometric endpoint/Martin limits and exact retained heights
remain to be established for the corrected fixed-comb construction.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

theorem tendsto_moving_retained_abel_real_series {E : Set ℝ}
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
    Tendsto (fun n => offDiagonalSeries (extendedFiniteLeft K perms n) (extendedFiniteRight K perms n)
      (extendedFiniteCoordinate K perms n) (continuous_extendedFiniteCoordinate K perms n)
      (extendedFiniteCoordinate_offDiagonal K perms n) k) atTop
      (𝓝 (offDiagonalSeries (fun j => (enum j).left) (fun j => (enum j).right)
        (infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
        (continuous_infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden)
        (infiniteCoordinateFamily_offDiagonal hE hmin hU enum D labels ha hb hk hk1 hden) k)) := by
  obtain ⟨c, hc, hpos⟩ := exists_positive_infiniteMartin_in_gap enum D labels ha hb hG k
  obtain ⟨bound, hsum, _, hbound⟩ := exists_eventually_summable_retained_abel_bound hN K perms
    height hs hh hheight k hc (hleft k) (hright k)
    (continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden) hMconv hpos
  apply tendsto_moving_offDiagonalSeries _ _ _ _ _ _ _ _ _ _ k hleft hright
    (tendstoLocallyUniformly_extendedFiniteCoordinate hE hmin hU enum D labels ha hb hG hk hk1 hden
      hN hNpos K perms hleft hright hMconv k) bound hsum
  exact hbound

#print axioms tendsto_moving_retained_abel_real_series

end Cantor.InverseSpectral.InfiniteAbel
