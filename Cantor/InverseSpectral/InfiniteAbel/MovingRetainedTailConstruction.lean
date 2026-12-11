module

public import Cantor.InverseSpectral.InfiniteAbel.RetainedHeightTailBound

/-! # Constructed common summable Abel tails for exact retained-height approximants

The genus tends to infinity, selected endpoints converge, and the actual
finite Martin functions converge locally uniformly to a continuous limit
with a positive gap witness. These facts construct the common separator;
exact retained summable slit heights then discharge the entire Banach-tail
majorant. No moving finite density or supplied Abel-tail estimate is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open Cantor.Operators Cantor.InverseSpectral.Realization
open scoped Topology

theorem exists_eventually_summable_retained_abel_bound
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (D : ∀ n, FiniteGapData (N n)) (labels : ∀ n, Fin (N n) ≃ Fin (N n))
    (height : ℕ → ℝ) (hs : Summable height) (hh : ∀ j, 0 ≤ height j)
    (hheight : ∀ n (j : Fin (N n)), (D n).finiteSlitHeight (labels n j) = height j.val)
    (k : ℕ) {a b c : ℝ} (hc : c ∈ Ioo a b)
    (ha : Tendsto (fun n => extendedFiniteLeft D labels n k) atTop (𝓝 a))
    (hb : Tendsto (fun n => extendedFiniteRight D labels n k) atTop (𝓝 b))
    {M : ℂ → ℝ} (hMc : Continuous M)
    (hconv : TendstoLocallyUniformly (fun n => (D n).finiteMartin) M atTop)
    (hpos : 0 < M (c : ℂ)) :
    ∃ bound : ℕ → ℝ, Summable bound ∧ (∀ j, 0 ≤ bound j) ∧
      ∀ᶠ n in atTop, ∀ j,
        ‖offDiagonalTerm (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
          (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
          (extendedFiniteCoordinate_offDiagonal D labels n) k j‖ ≤ bound j := by
  have hfree : ∀ z, freeMartin z ≤ M z := fun z =>
    ge_of_tendsto ((tendstoLocallyUniformlyOn_univ.mpr hconv).tendsto_at (mem_univ z))
      (Eventually.of_forall (fun n => (D n).freeMartin_le_finiteMartin z))
  obtain ⟨C, hC, hline⟩ := eventually_uniform_vertical_martin_separator hMc hfree
    (fun n z => (D n).freeMartin_le_finiteMartin z) hconv hpos
  have hlate : ∀ᶠ n in atTop, ∃ hk : k < N n,
      c ∈ Ioo ((D n).left (labels n ⟨k, hk⟩)) ((D n).right (labels n ⟨k, hk⟩)) := by
    filter_upwards [hN.eventually_gt_atTop k, (tendsto_order.mp ha).2 c hc.1,
      (tendsto_order.mp hb).1 c hc.2] with n hn hna hnb
    refine ⟨hn, ?_, ?_⟩
    · simpa only [extendedFiniteLeft, dif_pos hn] using hna
    · simpa only [extendedFiniteRight, dif_pos hn] using hnb
  have hbound := eventually_extendedFinite_abel_tail_bound D labels height hs hh hheight k hC.le hlate hline
  exact ⟨fun j => C * height j, hbound.1, fun j => mul_nonneg hC.le (hh j), hbound.2⟩

#print axioms exists_eventually_summable_retained_abel_bound

end Cantor.InverseSpectral.InfiniteAbel
