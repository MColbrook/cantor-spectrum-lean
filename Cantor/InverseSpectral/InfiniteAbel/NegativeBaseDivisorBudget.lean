module

public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseNormBound
public import Cantor.InverseSpectral.InfiniteAbel.GreenDivisorBudget

/-! # Actual divisor Green budgets at physical -1

Real-pole Green reciprocity and the proved finite-pole Martin comparison
give G(x,-1) ≤ 4 M(x) for every nonnegative divisor node. The genuine
Martin maximum in each original gap and summability of actual critical
heights then give a summable majorant uniform over all divisor angles.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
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

theorem negative_base_green_divisor_gap_bound (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc (enum j).left (enum j).right) :
    originalDenjoyGreen D x (-1) ≤ 4*infiniteMartin D (c j : ℂ) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  by_cases hxE : x ∈ E
  · rw [originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hxE]
    exact mul_nonneg (by norm_num) (infiniteMartin_nonneg D hG _)
  · have hx0 : 0 ≤ x := (hmin.2 (enum j).left_mem).trans hx.1
    have hxΩ : (x : ℂ) ∈ (realCarrier E)ᶜ := fun h => hxE h.2
    have hmΩ : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := by
      intro h
      have h0 := hmin.2 h.2
      norm_num at h0
    have hsym := originalDenjoyGreen_symm enum D labels ha hb hE hmin hU hk hden0 hxΩ hmΩ
    have hbnd := (originalGreen_negative_one_le_four_martin enum D labels ha hb hE hmin hU hk hden0 hG hxΩ hx0).trans
      (mul_le_mul_of_nonneg_left
        (infiniteMartin_gap_le_criticalLimit enum D labels ha hb hG hE hmin hU hk hk1 hden hs hroot j hx)
        (by norm_num))
    convert! hsym.trans_le hbnd using 1
    congr 1
    simp only [Complex.ofReal_neg, Complex.ofReal_one]

theorem exists_uniform_negativeBaseGreenLog_majorant {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ (realRay 0)ᶜ) :
    ∃ m : ℕ → ℝ, Summable m ∧ (∀ j, 0 ≤ m j) ∧
      ∀ j : ℕ, ∀ theta : Divisors ℕ, ∀ z ∈ K,
        ‖negativeBaseGreenLog enum D labels ha hb hE hmin hU hk
          (by simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num))
          (gapNode (enum j).left (enum j).right (theta j))
          ((hmin.2 (enum j).left_mem).trans (gapNode_mem_Icc (enum j).left_lt_right.le (theta j)).1) z‖ ≤ m j := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  obtain ⟨C, hC, hlog⟩ := exists_compact_negativeBaseGreenLog_bound enum D labels ha hb hE hmin hU hk hden0 hK hsub
  have hsum := (summable_actual_limiting_slit_heights enum D labels ha hb hE hmin hU hk hk1 hden hG hs hroot).1
  refine ⟨fun j => C*(4*infiniteMartin D (c j : ℂ)), (hsum.mul_left 4).mul_left C,
    fun j => mul_nonneg hC (mul_nonneg (by norm_num) (infiniteMartin_nonneg D hG _)), fun j theta z hz => ?_⟩
  exact (hlog _ _ z hz).trans (mul_le_mul_of_nonneg_left
    (negative_base_green_divisor_gap_bound enum D labels ha hb hE hmin hU hk hk1 hden hG hs hroot j
      (gapNode_mem_Icc (enum j).left_lt_right.le (theta j))) hC)

#print axioms negative_base_green_divisor_gap_bound
#print axioms exists_uniform_negativeBaseGreenLog_majorant

end Cantor.InverseSpectral.InfiniteAbel
