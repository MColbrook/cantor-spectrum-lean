module

public import Cantor.ThinSpectrum.ManuscriptIteration.Selection

/-! # Exact period and error estimates for the manuscript recursion

Stage n stores q_n, T_n and e_(n+1). Thus error n is at most
a/2^(n+1), and the scale restriction on error(n+1) is the manuscript's
e_(n+2) <= delta_(n+1)/4. No asymptotic or tolerance premise is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.ThinSpectrum.ManuscriptIteration

open Set Filter MeasureTheory Cantor.Operators
open scoped Topology BoundedContinuousFunction

variable (a : ℝ) (ha : 0<a)

theorem period_doubling (n : ℕ) :
    2*(sequence a ha n).period≤(sequence a ha (n+1)).period := by
  obtain ⟨N,hN,hT,hclose,hvol,he⟩ := sequence_step a ha n
  rw [hT]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (sequence a ha n).period_pos.le

theorem period_ge_two_pow (n : ℕ) : (2 : ℝ)^n≤(sequence a ha n).period := by
  induction n with
  | zero => change (2 : ℝ)^0≤1;norm_num
  | succ n ih =>
    calc
      (2 : ℝ)^(n+1)=2*2^n := by rw [pow_succ];ring
      _≤2*(sequence a ha n).period := mul_le_mul_of_nonneg_left ih (by norm_num)
      _≤_ := period_doubling a ha n

theorem period_ge_index_add_one (n : ℕ) : (n : ℝ)+1≤(sequence a ha n).period := by
  induction n with
  | zero => simp only [sequence_zero,initialStage,Nat.cast_zero,zero_add,le_refl]
  | succ n ih =>
    have hdouble := period_doubling a ha n
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem period_tendsto_atTop : Tendsto (fun n=>(sequence a ha n).period) atTop atTop :=
  tendsto_atTop_mono (fun n=>by linarith [period_ge_index_add_one a ha n])
    tendsto_natCast_atTop_atTop

theorem error_halving (n : ℕ) :
    (sequence a ha (n+1)).error≤(sequence a ha n).error/2 := by
  rw [sequence_error_eq]
  exact min_le_left _ _

theorem error_scale_bound (n : ℕ) :
    2*(sequence a ha (n+1)).error≤spectralScale (sequence a ha (n+1)).period/2 := by
  have he : (sequence a ha (n+1)).error≤spectralScale (sequence a ha (n+1)).period/4 := by
    rw [sequence_error_eq]
    exact min_le_right _ _
  linarith

theorem error_offset_bound (n k : ℕ) :
    (sequence a ha (n+k)).error≤(sequence a ha n).error*(1/2 : ℝ)^k := by
  induction k with
  | zero => simp only [Nat.add_zero,pow_zero,mul_one,le_refl]
  | succ k ih =>
    calc
      (sequence a ha (n+(k+1))).error=(sequence a ha ((n+k)+1)).error := by rw [Nat.add_assoc]
      _≤(sequence a ha (n+k)).error/2 := error_halving a ha (n+k)
      _≤((sequence a ha n).error*(1/2 : ℝ)^k)/2 := div_le_div_of_nonneg_right ih (by norm_num)
      _=(sequence a ha n).error*(1/2 : ℝ)^(k+1) := by rw [pow_succ];ring

theorem error_geometric_bound (n : ℕ) :
    (sequence a ha n).error≤(a/2)*(1/2 : ℝ)^n := by
  simpa only [Nat.zero_add,sequence_zero,initialStage] using error_offset_bound a ha 0 n

theorem error_paper_bound (n : ℕ) : (sequence a ha n).error≤a/(2 : ℝ)^(n+1) := by
  have he := error_geometric_bound a ha n
  have hform : (a/2)*(1/2 : ℝ)^n=a/(2 : ℝ)^(n+1) := by
    rw [pow_succ,div_pow,one_pow]
    ring
  exact he.trans_eq hform

theorem spectralScale_pos_lt_one (n : ℕ) :
    0<spectralScale (sequence a ha n).period ∧ spectralScale (sequence a ha n).period<1 := by
  refine ⟨Real.exp_pos _,?_⟩
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.sqrt_pos.mpr (sequence a ha n).period_pos))

#print axioms period_doubling
#print axioms period_ge_two_pow
#print axioms period_ge_index_add_one
#print axioms period_tendsto_atTop
#print axioms error_halving
#print axioms error_scale_bound
#print axioms error_offset_bound
#print axioms error_geometric_bound
#print axioms error_paper_bound
#print axioms spectralScale_pos_lt_one

end Cantor.ThinSpectrum.ManuscriptIteration
