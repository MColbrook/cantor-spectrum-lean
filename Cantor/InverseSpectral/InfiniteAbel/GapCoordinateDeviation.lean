module

public import Cantor.InverseSpectral.InfiniteAbel.PrefixMartinSeparator

/-! # Actual off-diagonal gap deviations controlled by the Martin function

Distinct complementary gaps are ordered, without an ordering assumption
on their enumeration. The actual vertical separator therefore gives the
same Martin bound on every other closed physical gap, including endpoints.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

theorem distinct_complementary_gaps_order {E : Set ℝ} (g h : ComplementaryGap E) (hne : g ≠ h) :
    g.right ≤ h.left ∨ h.right ≤ g.left := by
  by_contra hbad
  push_neg at hbad
  have hover : max g.left h.left < min g.right h.right :=
    max_lt_iff.mpr ⟨lt_min g.left_lt_right hbad.2, lt_min hbad.1 h.left_lt_right⟩
  obtain ⟨x, hxl, hxr⟩ := exists_between hover
  exact hne (ComplementaryGap.eq_of_mem_inter
    ⟨(le_max_left _ _).trans_lt hxl, hxr.trans_le (min_le_left _ _)⟩
    ⟨(le_max_right _ _).trans_lt hxl, hxr.trans_le (min_le_right _ _)⟩)

theorem coordinate_gap_deviation_le {E : Set ℝ} (g h : ComplementaryGap E) (hne : g ≠ h)
    {omega M : ℂ → ℝ} (hob : ∀ z, omega z ∈ Icc (0 : ℝ) 1) {c C : ℝ}
    (hc : c ∈ g.carrier)
    (hleft : ∀ z : ℂ, z.re < c → omega z ≤ C * M z)
    (hright : ∀ z : ℂ, c < z.re → 1 - omega z ≤ C * M z)
    {x : ℝ} (hx : x ∈ Icc h.left h.right) :
    |omega (x : ℂ) - if g.right ≤ h.left then 1 else 0| ≤ C * M (x : ℂ) := by
  rcases distinct_complementary_gaps_order g h hne with hgh | hhg
  · rw [ite_eq_left hgh]
    have hxr : c < (x : ℂ).re := by simp only [ofReal_re]; linarith [hc.2, hx.1]
    rw [abs_of_nonpos (by linarith [(hob (x : ℂ)).2])]
    linarith [hright (x : ℂ) hxr]
  · have hnot : ¬g.right ≤ h.left := by linarith [h.left_lt_right, g.left_lt_right]
    rw [ite_eq_right hnot, sub_zero, abs_of_nonneg (hob (x : ℂ)).1]
    apply hleft
    simp only [ofReal_re]
    linarith [hc.1, hx.2]

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))

include ha hb hG hE hmin hU hk hk1 hden

theorem exists_uniform_prefix_gap_martin_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n j : ℕ, j ≠ k → ∀ x ∈ Icc (enum j).left (enum j).right,
      |prefixHarmonicCoordinate enum D labels k n (x : ℂ) -
        if (enum k).right ≤ (enum j).left then 1 else 0| ≤ C * infiniteMartin D (x : ℂ) := by
  obtain ⟨c, hc, C, hC, hbound⟩ := exists_uniform_prefix_martin_separator enum D labels ha hb hG
    hE hmin hU hk hk1 hden k
  refine ⟨C, hC, fun n j hj x hx => ?_⟩
  exact coordinate_gap_deviation_le (enum k) (enum j) (fun h => hj (enum.injective h).symm)
    (prefixHarmonicCoordinate_mem_Icc enum D labels k n) hc (hbound n).1 (hbound n).2 hx

theorem exists_infinite_gap_martin_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, j ≠ k → ∀ x ∈ Icc (enum j).left (enum j).right,
      |infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden k (x : ℂ) -
        if (enum k).right ≤ (enum j).left then 1 else 0| ≤ C * infiniteMartin D (x : ℂ) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_prefix_gap_martin_bound enum D labels ha hb hG
    hE hmin hU hk hk1 hden k
  refine ⟨C, hC, fun j hj x hx => ?_⟩
  exact le_of_tendsto ((tendsto_prefixHarmonicCoordinate_pointwise hE hmin hU enum D labels ha hb
    hk hk1 hden k (x : ℂ)).sub_const (if (enum k).right ≤ (enum j).left then 1 else 0)).abs
    (Eventually.of_forall (fun n => hbound n j hj x hx))

#print axioms distinct_complementary_gaps_order
#print axioms coordinate_gap_deviation_le
#print axioms exists_uniform_prefix_gap_martin_bound
#print axioms exists_infinite_gap_martin_bound

end Cantor.InverseSpectral.InfiniteAbel
