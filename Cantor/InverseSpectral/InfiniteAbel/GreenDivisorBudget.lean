module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBaseComparison
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenAllPoles
public import Cantor.InverseSpectral.InfiniteAbel.AngularDivisors
public import Cantor.InverseSpectral.Realization.Boundary.SummableHeights

/-! # Actual summable Green budgets on the entire original divisor torus

Actual Green/Harnack comparison and the genuine Martin maximum in each
closed physical gap give a uniform Green bound for all divisor nodes,
including both endpoints. The already proved summability of the actual
critical heights makes this a summable majorant independent of the
divisor. No Parreau-Widom or Blaschke condition is supplied as a premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa G : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
  (hG : ∀ n, (∑ j : Fin n, ((D n).right j-(D n).left j)) ≤ G)
  {s : ℕ → ℕ} (hs : StrictMono s) {c : ℕ → ℝ}
  (hroot : ∀ j, Tendsto (fun n => extendedCriticalRoot D labels
    (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))

include ha hb hE hmin hU hk hk1 hden hG hs hroot

theorem exists_uniform_green_divisor_gap_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ x ∈ Icc (enum j).left (enum j).right,
      originalDenjoyGreen D x I ≤ C*infiniteMartin D (c j : ℂ) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  obtain ⟨C, hC, hbound⟩ := exists_originalGreen_le_martin_at_I enum D labels ha hb hE hmin hU hk hden0 hG
  refine ⟨C, hC, fun j x hx => ?_⟩
  by_cases hxE : x ∈ E
  · rw [originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hxE]
    exact mul_nonneg hC (infiniteMartin_nonneg D hG _)
  · have hx0 : 0 ≤ x := (hmin.2 (enum j).left_mem).trans hx.1
    have hxΩ : (x : ℂ) ∈ (realCarrier E)ᶜ := fun h => hxE h.2
    exact (hbound x hx0 hxΩ).trans (mul_le_mul_of_nonneg_left
      (infiniteMartin_gap_le_criticalLimit enum D labels ha hb hG hE hmin hU hk hk1 hden hs hroot j hx) hC)

theorem exists_summable_uniform_green_divisor_majorant :
    ∃ m : ℕ → ℝ, Summable m ∧ (∀ j, 0 ≤ m j) ∧
      ∀ theta : Divisors ℕ, ∀ j : ℕ,
        originalDenjoyGreen D (gapNode (enum j).left (enum j).right (theta j)) I ≤ m j := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_green_divisor_gap_bound enum D labels ha hb
    hE hmin hU hk hk1 hden hG hs hroot
  have hsum := (summable_actual_limiting_slit_heights enum D labels ha hb hE hmin hU
    hk hk1 hden hG hs hroot).1
  refine ⟨fun j => C*infiniteMartin D (c j : ℂ), hsum.mul_left C,
    fun j => mul_nonneg hC (infiniteMartin_nonneg D hG _), fun theta j => ?_⟩
  exact hbound j _ (gapNode_mem_Icc (enum j).left_lt_right.le (theta j))

theorem summable_originalGreen_divisor_nodes (theta : Divisors ℕ) :
    Summable (fun j => originalDenjoyGreen D (gapNode (enum j).left (enum j).right (theta j)) I) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  obtain ⟨m, hm, _, hbound⟩ := exists_summable_uniform_green_divisor_majorant enum D labels ha hb
    hE hmin hU hk hk1 hden hG hs hroot
  exact Summable.of_nonneg_of_le
    (fun j => originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 _ I)
    (hbound theta) hm

#print axioms exists_uniform_green_divisor_gap_bound
#print axioms exists_summable_uniform_green_divisor_majorant
#print axioms summable_originalGreen_divisor_nodes

end Cantor.InverseSpectral.InfiniteAbel
