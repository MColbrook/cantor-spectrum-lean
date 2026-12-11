module

public import Cantor.ThinSpectrum.ManuscriptIteration.Estimates
public import Cantor.ThinSpectrum.LPCompletion
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The literal manuscript uniform limit, strict norm and exact tails

Summable Banach-space increments construct the actual uniform limit.
The first increment remains strict, separately from the geometric tail,
so the asserted bound is strictly less than a. Stage n stores e_(n+1).
The final tail estimate is exactly 2e_(n+1), not just an unspecified
geometric error bound. Actual periodic approximants prove LP membership.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.ThinSpectrum.ManuscriptIteration

open Set Filter MeasureTheory Cantor.Operators
open scoped Topology BoundedContinuousFunction BigOperators

variable (a : ℝ) (ha : 0<a)

def increment (n : ℕ) : ℝ→ᵇℝ :=
  (sequence a ha (n+1)).potential-(sequence a ha n).potential

theorem increment_norm_lt (n : ℕ) : ‖increment a ha n‖<(sequence a ha n).error :=
  (sequence_increment_and_spectral_bound a ha n).1

theorem geometric_budget_hasSum (C : ℝ) :
    HasSum (fun k : ℕ=>C*(1/2 : ℝ)^k) (2*C) := by
  have hg := hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖<1)
  convert! hg.mul_left C using 1 <;> norm_num <;> ring

theorem summable_increment : Summable (increment a ha) :=
  (geometric_budget_hasSum (a/2)).summable.of_norm_bounded
    (fun n=>(increment_norm_lt a ha n).le.trans (error_geometric_bound a ha n))

def limitPotential : ℝ→ᵇℝ := ∑'n,increment a ha n

theorem sum_increment (n : ℕ) :
    (∑k∈Finset.range n,increment a ha k)=(sequence a ha n).potential := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,sequence_zero,initialStage]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    dsimp only [increment]
    abel

theorem sequence_tendsto_limitPotential :
    Tendsto (fun n=>(sequence a ha n).potential) atTop (𝓝 (limitPotential a ha)) := by
  have ht := (summable_increment a ha).hasSum.tendsto_sum_nat
  simpa only [sum_increment,limitPotential] using! ht

theorem limit_sub_eq_tail (n : ℕ) :
    limitPotential a ha-(sequence a ha n).potential=∑'k,increment a ha (k+n) := by
  rw [sub_eq_iff_eq_add]
  have ht := (summable_increment a ha).sum_add_tsum_nat_add n
  rw [sum_increment] at ht
  exact ht.symm.trans (add_comm _ _)

theorem norm_limit_sub_le (n : ℕ) :
    ‖limitPotential a ha-(sequence a ha n).potential‖≤2*(sequence a ha n).error := by
  rw [limit_sub_eq_tail]
  apply tsum_of_norm_bounded (geometric_budget_hasSum (sequence a ha n).error)
  intro k
  have herror : (sequence a ha (k+n)).error≤(sequence a ha n).error*(1/2 : ℝ)^k := by
    simpa only [Nat.add_comm] using error_offset_bound a ha n k
  exact (increment_norm_lt a ha (k+n)).le.trans herror

theorem norm_limit_sub_scale (n : ℕ) :
    ‖limitPotential a ha-(sequence a ha (n+1)).potential‖≤2*(sequence a ha (n+1)).error ∧
      2*(sequence a ha (n+1)).error≤spectralScale (sequence a ha (n+1)).period/2 :=
  ⟨norm_limit_sub_le a ha (n+1),error_scale_bound a ha n⟩

theorem limitPotential_norm_lt : ‖limitPotential a ha‖<a := by
  have hfirst : ‖(sequence a ha 1).potential‖<a/2 := by
    simpa only [increment,sequence_zero,initialStage,sub_zero] using increment_norm_lt a ha 0
  have htail := norm_limit_sub_le a ha 1
  have hhalf := error_halving a ha 0
  have hhalf' : 2*(sequence a ha 1).error≤a/2 := by
    simp only [sequence_zero,initialStage] at hhalf
    linarith
  have hnorm : ‖limitPotential a ha‖≤
      ‖limitPotential a ha-(sequence a ha 1).potential‖+‖(sequence a ha 1).potential‖ := by
    calc
      _=‖(limitPotential a ha-(sequence a ha 1).potential)+(sequence a ha 1).potential‖ := by congr 1;abel
      _≤_ := norm_add_le _ _
  linarith

theorem limitPotential_limitPeriodic : Cantor.LimitPeriodic (limitPotential a ha) :=
  ⟨fun n=>(sequence a ha n).potential,sequence_tendsto_limitPotential a ha,
    fun n=>⟨(sequence a ha n).period,(sequence a ha n).period_pos,(sequence a ha n).periodic⟩⟩

theorem exists_literal_manuscript_limit {alpha : ℝ} (halpha : 0<alpha) :
    ∃q : ℝ→ᵇℝ,Cantor.LimitPeriodic q ∧ ‖q‖ < initialBudget alpha ∧
      Tendsto (fun n=>(sequence (initialBudget alpha) (initialBudget_pos halpha) n).potential)
        atTop (𝓝 q) ∧
      ∀n : ℕ,‖q-(sequence (initialBudget alpha) (initialBudget_pos halpha) (n+1)).potential‖≤
        2*(sequence (initialBudget alpha) (initialBudget_pos halpha) (n+1)).error ∧
        2*(sequence (initialBudget alpha) (initialBudget_pos halpha) (n+1)).error≤
          spectralScale (sequence (initialBudget alpha) (initialBudget_pos halpha) (n+1)).period/2 :=
  ⟨limitPotential (initialBudget alpha) (initialBudget_pos halpha),
    limitPotential_limitPeriodic _ _,limitPotential_norm_lt _ _,sequence_tendsto_limitPotential _ _,
    norm_limit_sub_scale _ _⟩

#print axioms increment_norm_lt
#print axioms geometric_budget_hasSum
#print axioms summable_increment
#print axioms sum_increment
#print axioms sequence_tendsto_limitPotential
#print axioms limit_sub_eq_tail
#print axioms norm_limit_sub_le
#print axioms norm_limit_sub_scale
#print axioms limitPotential_norm_lt
#print axioms limitPotential_limitPeriodic
#print axioms exists_literal_manuscript_limit

end Cantor.ThinSpectrum.ManuscriptIteration
