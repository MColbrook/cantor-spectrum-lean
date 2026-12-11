module

public import Cantor.AlmostPeriodic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-! # The complete space of actual limit-periodic potentials

The closure of actual positive-period continuous bounded potentials is a
complete metric space. Sequential closure identifies it with precisely the
paper's uniform-limit definition of limit periodicity. This supplies a
complete ambient space for simultaneous quantitative spectral covers.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set Filter
open scoped BoundedContinuousFunction Topology

def periodicPotentials : Set (ℝ →ᵇ ℝ) :=
  {V | ∃ T : ℝ, 0 < T ∧ Function.Periodic (V:ℝ→ℝ) T}

abbrev LPCompletion := closure periodicPotentials

instance completeSpace_LPCompletion : CompleteSpace LPCompletion :=
  (isClosed_closure : IsClosed (closure periodicPotentials)).isComplete.completeSpace_coe

theorem mem_closure_periodic_iff_limitPeriodic (V : ℝ →ᵇ ℝ) :
    V∈closure periodicPotentials ↔ Cantor.LimitPeriodic V := by
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨F,hF,hlim⟩
    exact ⟨F,hlim,hF⟩
  · rintro ⟨F,hlim,hF⟩
    exact ⟨F,hF,hlim⟩

theorem exists_periodic_approx_of_mem_completion (V : LPCompletion) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ W : ℝ →ᵇ ℝ, W∈periodicPotentials ∧ ‖W-V.val‖ < epsilon := by
  obtain ⟨W,hW,hdist⟩ := Metric.mem_closure_iff.mp V.property epsilon hepsilon
  exact ⟨W,hW,by simpa only [dist_eq_norm,norm_sub_rev] using hdist⟩

def zeroCompletion : LPCompletion :=
  ⟨0,subset_closure ⟨1,by norm_num,fun x => by simp⟩⟩

theorem exists_small_completion_mem_iInter {G : ℕ → Set LPCompletion}
    (hopen : ∀ n, IsOpen (G n)) (hdense : ∀ n, Dense (G n)) {r : ℝ} (hr : 0 < r) :
    ∃ V : LPCompletion, ‖V.val‖ < r ∧ ∀ n, V∈G n := by
  have hG := dense_iInter_of_isOpen_nat hopen hdense
  have hball : (Metric.ball zeroCompletion r).Nonempty := Metric.nonempty_ball.mpr hr
  obtain ⟨V,hV,hGV⟩ := hG.inter_open_nonempty (Metric.ball zeroCompletion r) Metric.isOpen_ball hball
  refine ⟨V,?_,fun n => mem_iInter.mp hGV n⟩
  change dist V.val (0 : ℝ →ᵇ ℝ) < r at hV
  simpa only [dist_zero_right] using hV

#print axioms mem_closure_periodic_iff_limitPeriodic
#print axioms exists_small_completion_mem_iInter

end Cantor.ThinSpectrum
