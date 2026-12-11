module

public import Cantor.InverseSpectral.InfiniteAbel.MovingAbelTermConvergence

/-! # Actual Banach-space convergence of Abel sums with moving endpoints

Each moving term has genuine BCF-norm convergence on the entire product
divisor torus. Canonical Tannery uses an eventual common summable majorant
to pass through the sum. The explicit estimate is a geometric premise
which the corrected-family application must discharge from its actual
retained slit heights; it is not postulated in a main inverse theorem.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter
open scoped Topology BigOperators BoundedContinuousFunction

theorem tendsto_moving_offDiagonalSeries
    (a b : ℕ → ℕ → ℝ) (A B : ℕ → ℝ) (F : ℕ → ℕ → ℂ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hF : ∀ n k, Continuous (F n k)) (hc : ∀ k, Continuous (omega k))
    (heF : ∀ n k j, j ≠ k → F n k (b n j : ℂ) = F n k (a n j : ℂ))
    (he : ∀ k j, j ≠ k → omega k (B j : ℂ) = omega k (A j : ℂ))
    (k : ℕ) (ha : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 (A j)))
    (hb : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 (B j)))
    (hconv : TendstoLocallyUniformly (fun n => F n k) (omega k) atTop)
    (bound : ℕ → ℝ) (hs : Summable bound)
    (hbound : ∀ᶠ n in atTop, ∀ j,
      ‖offDiagonalTerm (a n) (b n) (F n) (hF n) (heF n) k j‖ ≤ bound j) :
    Tendsto (fun n => offDiagonalSeries (a n) (b n) (F n) (hF n) (heF n) k) atTop
      (𝓝 (offDiagonalSeries A B omega hc he k)) := by
  apply tendsto_tsum_of_dominated_convergence hs
    (fun j => tendsto_moving_offDiagonalTerm a b A B F omega hF hc heF he k j (ha j) (hb j) hconv)
  exact hbound

#print axioms tendsto_moving_offDiagonalSeries

end Cantor.InverseSpectral.InfiniteAbel
