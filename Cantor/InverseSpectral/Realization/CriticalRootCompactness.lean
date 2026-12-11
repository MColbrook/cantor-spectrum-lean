module

public import Cantor.InverseSpectral.Realization.FiniteCombMapping
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Compactness.Compact

/-! # Actual compactness of all labelled finite critical roots

Finite spectral data are ordered spatially; the independent original gap
labels are retained by a permutation. Extending by the original lower
endpoint gives a sequence in the genuine countable product of compact
physical gaps. Tychonoff and first-countable sequential compactness extract
one subsequence converging in every fixed gap, with no critical-root limit
or normal-family convergence hypothesis.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Filter Set
open scoped Topology

def extendedCriticalRoot (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
    (a : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if h : j<n then (D n).criticalRoot (labels n ⟨j,h⟩) else a j

theorem extendedCriticalRoot_mem (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
    (a b : ℕ → ℝ) (hab : ∀j, a j≤b j)
    (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
    (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val) (n j : ℕ) :
    extendedCriticalRoot D labels a n j∈Icc (a j) (b j) := by
  unfold extendedCriticalRoot
  split_ifs with h
  · have hc := Ioo_subset_Icc_self ((D n).criticalRoot_mem (labels n ⟨j,h⟩))
    simpa only [ha,hb] using hc
  · exact ⟨le_rfl,hab j⟩

theorem exists_criticalRoot_subsequence (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
    (a b : ℕ → ℝ) (hab : ∀j, a j≤b j)
    (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
    (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val) :
    ∃c : ℕ → ℝ, (∀j, c j∈Icc (a j) (b j)) ∧ ∃s : ℕ → ℕ,
      StrictMono s ∧ ∀j, Tendsto (fun n => extendedCriticalRoot D labels a (s n) j) atTop (𝓝 (c j)) := by
  have hK : IsCompact {c : ℕ → ℝ | ∀j, c j∈Icc (a j) (b j)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨c,hc,s,hs,hlim⟩ := hK.isSeqCompact
    (fun n => extendedCriticalRoot_mem D labels a b hab ha hb n)
  refine ⟨c,hc,s,hs,?_⟩
  exact tendsto_pi_nhds.mp hlim

#print axioms extendedCriticalRoot_mem
#print axioms exists_criticalRoot_subsequence

end Cantor.InverseSpectral.Realization
