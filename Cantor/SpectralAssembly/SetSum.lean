module

public import Cantor.CoverAsymptotics.FiniteSumCovers
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Tactic.Choose

/-!
# Closedness of finite lower-bounded spectral sums

The finite sum of closed lower-bounded subsets of the real line is closed.
The right-hand side is the genuine Minkowski sum; no closure is inserted.
This proves the set-theoretic step of Lemma 4.2, not the operator spectral
theorem itself. The compact-subsequence proof follows the manuscript.
-/

@[expose] public section

namespace Cantor.SpectralAssembly

open Set Filter
open scoped Pointwise Topology BigOperators

theorem bddBelow_add {A B : Set ℝ} (hA : BddBelow A) (hB : BddBelow B) :
    BddBelow (A+B) := by
  obtain ⟨a0,ha0⟩ := hA
  obtain ⟨b0,hb0⟩ := hB
  refine ⟨a0+b0,?_⟩
  rintro x ⟨a,ha,b,hb,rfl⟩
  exact add_le_add (ha0 ha) (hb0 hb)

/-- Lower bounds control both coordinates of a convergent sequence of sums,
so a common convergent subsequence supplies a limit in the actual sum. -/
theorem isClosed_add_of_bddBelow {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B)
    (hAb : BddBelow A) (hBb : BddBelow B) : IsClosed (A+B) := by
  classical
  apply IsSeqClosed.isClosed
  intro u x hu hux
  choose a ha b hb hab using hu
  obtain ⟨a0,ha0⟩ := hAb
  obtain ⟨b0,hb0⟩ := hBb
  obtain ⟨upper,hupper⟩ := hux.bddAbove_range
  have habounded : ∀ n, a n ∈ Icc a0 (upper-b0) := by
    intro n
    refine ⟨ha0 (ha n),?_⟩
    have huupper := hupper (mem_range_self n)
    have hblower := hb0 (hb n)
    linarith [hab n]
  obtain ⟨alimit,_halimit,phi,hphi,halim⟩ := isCompact_Icc.tendsto_subseq habounded
  have halimit : alimit ∈ A := hA.mem_of_tendsto halim
    (Eventually.of_forall (fun n => ha (phi n)))
  have hblim : Tendsto (b ∘ phi) atTop (𝓝 (x-alimit)) := by
    convert (hux.comp hphi.tendsto_atTop).sub halim using 1
    funext n
    simp only [Function.comp_apply]
    linarith [hab (phi n)]
  have hblimit : x-alimit ∈ B := hB.mem_of_tendsto hblim
    (Eventually.of_forall (fun n => hb (phi n)))
  exact ⟨alimit,halimit,x-alimit,hblimit,by ring⟩

theorem isClosed_finset_sum_of_bddBelow {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (hA : ∀ i ∈ s, IsClosed (A i)) (hAb : ∀ i ∈ s, BddBelow (A i)) :
    IsClosed (∑ i ∈ s, A i) ∧ BddBelow (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simp
    · refine ⟨0,?_⟩
      intro x hx
      have hx0 : x=0 := by simpa using hx
      exact hx0.ge
  | @insert i s hi ih =>
    have hsA : ∀ j ∈ s, IsClosed (A j) := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hsAb : ∀ j ∈ s, BddBelow (A j) := fun j hj => hAb j (Finset.mem_insert_of_mem hj)
    obtain ⟨hsclosed,hsbdd⟩ := ih hsA hsAb
    rw [Finset.sum_insert hi]
    exact ⟨isClosed_add_of_bddBelow (hA i (Finset.mem_insert_self ..)) hsclosed
      (hAb i (Finset.mem_insert_self ..)) hsbdd,
      bddBelow_add (hAb i (Finset.mem_insert_self ..)) hsbdd⟩

/-- Arbitrary finite indexed lower-bounded real spectral sets have a closed
Minkowski sum, with no closure needed on that sum. -/
theorem isClosed_finite_sum_of_bddBelow {ι : Type*} [Fintype ι] (A : ι → Set ℝ)
    (hA : ∀ i, IsClosed (A i)) (hAb : ∀ i, BddBelow (A i)) :
    IsClosed (∑ i, A i) :=
  (isClosed_finset_sum_of_bddBelow Finset.univ A (fun i _ => hA i) (fun i _ => hAb i)).1

theorem minkowskiCopies_closed_bddBelow {A : Set ℝ} (hA : IsClosed A) (hAb : BddBelow A)
    (k : ℕ) : IsClosed (Cantor.minkowskiCopies k A) ∧ BddBelow (Cantor.minkowskiCopies k A) := by
  induction k with
  | zero =>
    constructor
    · exact isClosed_singleton
    · exact ⟨0,by intro x hx; exact (mem_singleton_iff.mp hx).ge⟩
  | succ k ih =>
    exact ⟨isClosed_add_of_bddBelow ih.1 hA ih.2 hAb,bddBelow_add ih.2 hAb⟩

#print axioms isClosed_add_of_bddBelow
#print axioms isClosed_finset_sum_of_bddBelow
#print axioms isClosed_finite_sum_of_bddBelow
#print axioms minkowskiCopies_closed_bddBelow

end Cantor.SpectralAssembly
