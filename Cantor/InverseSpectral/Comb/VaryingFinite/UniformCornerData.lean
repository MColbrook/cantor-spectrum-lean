module

public import Cantor.InverseSpectral.Comb.VaryingFinite.BudgetedOrigin

/-! # Constructed common isolated-corner data for actual varying finite combs

Distinct positive limiting bases and positive limiting heights supply
one common corner radius after an actual finite tail. Convergence gives
the required inequalities, and physical endpoint localization supplies
the common Pick support bound. These are conclusions, not compactness
hypotheses on the corrected spectra.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem exists_positive_below_finite_function {J : Type*} [Fintype J]
    (a : J → ℝ) (ha : ∀ j, 0 < a j) : ∃ r > 0, ∀ j, r < a j := by
  classical
  have aux (S : Finset J) : ∃ r > 0, ∀ j ∈ S, r < a j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert j S hj ih =>
      obtain ⟨r,hr,hS⟩ := ih
      refine ⟨min r (a j/2),lt_min hr (half_pos (ha j)),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with hkj | hk
      · rw [hkj]
        exact (min_le_right _ _).trans_lt (by linarith [ha j])
      · exact (min_le_left _ _).trans_lt (hS k hk)
  obtain ⟨r,hr,hbelow⟩ := aux Finset.univ
  exact ⟨r,hr,fun j => hbelow j (Finset.mem_univ j)⟩

theorem exists_actual_uniform_corner_data {N : ℕ}
    (D : ℕ → FiniteGapData N) (K : FiniteGapData N) (j : Fin N) {G : ℝ}
    (hG : ∀ n, (∑ k : Fin N, ((D n).right k-(D n).left k)) ≤ G)
    (hposition : ∀ k, Tendsto (fun n => (D n).finiteSlitBase k) atTop (𝓝 (K.finiteSlitBase k)))
    (hheight : Tendsto (fun n => (D n).finiteSlitHeight j) atTop (𝓝 (K.finiteSlitHeight j))) :
    ∃ R S U : ℝ, 0 < R ∧ R < K.finiteSlitBase j ∧ R < K.finiteSlitHeight j ∧
      (∀ k, k ≠ j → R < |K.finiteSlitBase k-K.finiteSlitBase j|) ∧
      ∃ n0 : ℕ, ∀ n, n0 ≤ n → (D n).pickSupportRadius ≤ S ∧
        (D n).finiteSlitBase j ≤ U ∧ R < (D n).finiteSlitBase j ∧
        R < (D n).finiteSlitHeight j ∧
        ∀ k, k ≠ j → R < |(D n).finiteSlitBase k-(D n).finiteSlitBase j| := by
  obtain ⟨R0,S,hR0,n0,hcommon⟩ := exists_eventual_uniform_pick_support D K.finiteCombData hG hposition
  let a : Fin N → ℝ := fun k => if k = j then min (K.finiteSlitBase j) (K.finiteSlitHeight j)
    else |K.finiteSlitBase k-K.finiteSlitBase j|
  have ha (k : Fin N) : 0 < a k := by
    dsimp only [a]
    split_ifs with hkj
    · exact lt_min (K.finiteSlitBase_pos j) (K.finiteSlitHeight_pos j)
    · exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hkj (K.finiteSlitBase_strictMono.injective h)))
  obtain ⟨r,hr,hbelow⟩ := exists_positive_below_finite_function a ha
  have hrboth : r < K.finiteSlitBase j ∧ r < K.finiteSlitHeight j := by
    simpa only [a,if_pos rfl,lt_min_iff] using hbelow j
  have hrbase := hrboth.1
  have hrheight := hrboth.2
  have hrsep (k : Fin N) (hkj : k ≠ j) : r < |K.finiteSlitBase k-K.finiteSlitBase j| := by
    simpa only [a,if_neg hkj] using hbelow k
  let R : ℝ := min R0 (r/2)
  have hR : 0 < R := lt_min hR0 (half_pos hr)
  have hRr : R < r := (min_le_right _ _).trans_lt (by linarith)
  let U : ℝ := K.finiteSlitBase j+1
  have hupper : ∀ᶠ n in atTop, (D n).finiteSlitBase j < U :=
    (hposition j).eventually (gt_mem_nhds (by dsimp only [U];linarith))
  have hh : ∀ᶠ n in atTop, r/2 < (D n).finiteSlitHeight j :=
    hheight.eventually (lt_mem_nhds (by linarith))
  have hs : ∀ᶠ n in atTop, ∀ k, k ≠ j → r/2 < |(D n).finiteSlitBase k-(D n).finiteSlitBase j| := by
    apply Filter.eventually_all.mpr
    intro k
    by_cases hkj : k = j
    · exact Eventually.of_forall (fun n hk => False.elim (hk hkj))
    · filter_upwards [((hposition k).sub (hposition j)).abs.eventually
        (lt_mem_nhds (show r/2 < |K.finiteSlitBase k-K.finiteSlitBase j| by linarith [hrsep k hkj]))] with n hn hne
      exact hn
  obtain ⟨n1,hn1⟩ := eventually_atTop.mp (hupper.and (hh.and hs))
  refine ⟨R,S,U,hR,hRr.trans hrbase,hRr.trans hrheight,
    fun k hk => hRr.trans (hrsep k hk),max n0 n1,fun n hn => ?_⟩
  have hn0 := (le_max_left n0 n1).trans hn
  have hn1' := (le_max_right n0 n1).trans hn
  exact ⟨(hcommon n hn0).1,(hn1 n hn1').1.le,
    (min_le_left _ _).trans_lt ((hcommon n hn0).2 j),
    (min_le_right _ _).trans_lt (hn1 n hn1').2.1,
    fun k hk => (min_le_right _ _).trans_lt ((hn1 n hn1').2.2 k hk)⟩

theorem tendsto_real_of_nat_add_tail {f : ℕ → ℝ} {v : ℝ} (n0 : ℕ)
    (h : Tendsto (fun n => f (n+n0)) atTop (𝓝 v)) : Tendsto f atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h) epsilon hepsilon)
  filter_upwards [eventually_ge_atTop (N+n0)] with n hn
  have hindex : N ≤ n-n0 := by omega
  have heq : (n-n0)+n0 = n := by omega
  simpa only [heq] using hN (n-n0) hindex

#print axioms exists_positive_below_finite_function
#print axioms exists_actual_uniform_corner_data
#print axioms tendsto_real_of_nat_add_tail

end Cantor.InverseSpectral.Comb
