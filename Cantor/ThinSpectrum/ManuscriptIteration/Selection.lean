module

public import Cantor.ThinSpectrum.EveryLargePeriod

/-! # The literal periodic recursion in manuscript Proposition 2.1

This supplements the separately proved Baire proof of the proposition.
It constructs the manuscript's actual q_n, T_n and e_(n+1), rather than
claiming that an alternative selection proves the literal recursion.
Every step uses the already kernel-checked every-large-integer-period
approximation, at energy window [-3,3] and coupling one.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.ThinSpectrum.ManuscriptIteration

open Set Filter MeasureTheory Cantor.Operators
open scoped Topology BoundedContinuousFunction

def spectralScale (T : ℝ) : ℝ := Real.exp (-Real.sqrt T)

def initialBudget (alpha : ℝ) : ℝ := min (alpha/3) (1/4)

theorem initialBudget_pos {alpha : ℝ} (ha : 0<alpha) : 0 < initialBudget alpha :=
  lt_min (by positivity) (by norm_num)

structure Stage where
  potential : ℝ→ᵇℝ
  period : ℝ
  period_pos : 0<period
  periodic : Function.Periodic (potential : ℝ→ℝ) period
  error : ℝ
  error_pos : 0<error

def IsStep (s t : Stage) : Prop :=
  ∃N : ℕ,2≤N ∧ t.period=(N : ℝ)*s.period ∧
    ‖t.potential-s.potential‖<s.error ∧
    volume (schrodingerSpectrum t.potential∩Icc (-3) 3)≤ENNReal.ofReal (spectralScale t.period) ∧
    t.error=min (s.error/2) (spectralScale t.period/4)

theorem exists_step (s : Stage) : ∃t : Stage,IsStep s t := by
  obtain ⟨N,hN⟩ := ((eventually_exponentially_thin_periodic_approximation s.potential
    s.period_pos s.periodic s.error_pos (by norm_num : (0 : ℝ)≤3)).and
      (eventually_ge_atTop (2 : ℕ))).exists
  obtain ⟨hNp,U,hUper,hclose,hvolume⟩ := hN.1
  let T : ℝ := (N : ℝ)*s.period
  have hT : 0<T := mul_pos (by exact_mod_cast hNp) s.period_pos
  let t : Stage := ⟨U,T,hT,hUper,min (s.error/2) (spectralScale T/4),
    lt_min (div_pos s.error_pos (by norm_num)) (div_pos (Real.exp_pos _) (by norm_num))⟩
  exact ⟨t,N,hN.2,rfl,hclose,hvolume,rfl⟩

def nextStage (s : Stage) : Stage := Classical.choose (exists_step s)

theorem nextStage_spec (s : Stage) : IsStep s (nextStage s) :=
  Classical.choose_spec (exists_step s)

def initialStage (a : ℝ) (ha : 0<a) : Stage :=
  ⟨0,1,by norm_num,fun x=>by simp,a/2,by positivity⟩

def sequence (a : ℝ) (ha : 0<a) : ℕ→Stage :=
  Nat.rec (initialStage a ha) (fun _ s=>nextStage s)

@[simp] theorem sequence_zero (a : ℝ) (ha : 0<a) : sequence a ha 0=initialStage a ha := rfl

@[simp] theorem sequence_succ (a : ℝ) (ha : 0<a) (n : ℕ) :
    sequence a ha (n+1)=nextStage (sequence a ha n) := rfl

theorem sequence_step (a : ℝ) (ha : 0<a) (n : ℕ) :
    IsStep (sequence a ha n) (sequence a ha (n+1)) := nextStage_spec _

theorem sequence_error_eq (a : ℝ) (ha : 0<a) (n : ℕ) :
    (sequence a ha (n+1)).error=min ((sequence a ha n).error/2)
      (spectralScale (sequence a ha (n+1)).period/4) := by
  obtain ⟨N,hN,hT,hclose,hvol,he⟩ := sequence_step a ha n
  exact he

theorem sequence_increment_and_spectral_bound (a : ℝ) (ha : 0<a) (n : ℕ) :
    ‖(sequence a ha (n+1)).potential-(sequence a ha n).potential‖<(sequence a ha n).error ∧
    volume (schrodingerSpectrum (sequence a ha (n+1)).potential∩Icc (-3) 3)≤
      ENNReal.ofReal (spectralScale (sequence a ha (n+1)).period) := by
  obtain ⟨N,hN,hT,hclose,hvol,he⟩ := sequence_step a ha n
  exact ⟨hclose,hvol⟩

#print axioms initialBudget_pos
#print axioms exists_step
#print axioms nextStage_spec
#print axioms sequence_zero
#print axioms sequence_succ
#print axioms sequence_step
#print axioms sequence_error_eq
#print axioms sequence_increment_and_spectral_bound

end Cantor.ThinSpectrum.ManuscriptIteration
