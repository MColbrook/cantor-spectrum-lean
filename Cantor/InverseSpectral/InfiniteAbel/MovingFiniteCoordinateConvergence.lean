module

public import Cantor.InverseSpectral.InfiniteAbel.MovingDomainExhaustion

/-! # Actual moving finite coordinates converge to the constructed original coordinate

The target is the already constructed unique original-set coordinate.
Moving gap endpoint convergence proves local domain exhaustion, and
genuine corrected-Martin convergence proves the eventual boundary modulus
without any corrected-set density assumption. All compactness, separator
and harmonic-limit implications are discharged here. The two actual
geometric convergence premises must still be proved for the corrected
fixed-comb family before this theorem can be used in the full inverse.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

theorem tendstoLocallyUniformly_moving_finite_coordinate {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ ≃ ComplementaryGap E) (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)
    {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))
    {N : ℕ → ℕ} (K : ∀ n, FiniteGapData (N n))
    (hgap : ∀ g : ComplementaryGap E, ∃ i : ∀ n, Fin (N n),
      Tendsto (fun n => (K n).left (i n)) atTop (𝓝 g.left) ∧
        Tendsto (fun n => (K n).right (i n)) atTop (𝓝 g.right))
    (hMconv : TendstoLocallyUniformly (fun n => (K n).finiteMartin) (infiniteMartin D) atTop)
    (k : ℕ) (j : ∀ n, Fin (N n))
    (hleft : Tendsto (fun n => (K n).left (j n)) atTop (𝓝 (enum k).left))
    (hright : Tendsto (fun n => (K n).right (j n)) atTop (𝓝 (enum k).right)) :
    TendstoLocallyUniformly (fun n => (K n).normalizedHarmonicCoordinate (j n))
      (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden k) atTop := by
  obtain ⟨c, hc, hpos⟩ := exists_positive_infiniteMartin_in_gap enum D labels ha hb hG k
  have hmod := finite_coordinate_eventual_boundary_modulus (enum k) K j hleft hright
    (continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden) hMconv
    (fun x hx => infiniteMartin_zero_on_original enum D labels ha hb hmin hx) hc hpos
  obtain ⟨hoc, hoh, hob, hot⟩ :=
    infiniteHarmonicCoordinate_spec hE hmin hU enum D labels ha hb hk hk1 hden k
  apply tendstoLocallyUniformly_of_harmonic_exhaustion_and_eventual_trace hE hmin.1 hk
    (by simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num))
    (fun n => (K n).continuous_normalizedHarmonicCoordinate (j n))
    (fun n z => (K n).normalizedHarmonicCoordinate_mem_Icc (j n) z)
    (locally_eventually_harmonic_moving_coordinate hE hmin hU K hgap j) hmod hoc hoh hob
  exact hot

#print axioms tendstoLocallyUniformly_moving_finite_coordinate

end Cantor.InverseSpectral.InfiniteAbel
