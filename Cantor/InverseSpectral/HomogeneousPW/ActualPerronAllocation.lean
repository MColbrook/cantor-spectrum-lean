module

public import Cantor.InverseSpectral.HomogeneousPW.PerronCircleLower

/-! # Genuine harmonic allocations from the actual finite spectral density

The selected sets are the literal Jones--Marshall multiplicity cutoffs.
No measurable-set approximation, domain regularity, Poisson comparison or
harmonic-measure budget is assumed in this assembly theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators ENNReal

variable {N : ℕ} (D : FiniteGapData N)

def criticalAllocatedBoundary (kappa : ℝ) : Fin N→Set ℝ :=
  allocatedBoundary D.finiteBands D.criticalRadius (doubledInterval D.criticalRoot D.criticalRadius) (40/kappa)

theorem criticalAllocatedBoundary_properties {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈D.finiteBands,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r))) :
    (∀j,MeasurableSet (D.criticalAllocatedBoundary kappa j) ∧
      D.criticalAllocatedBoundary kappa j⊆D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j ∧
      kappa*D.criticalRadius j/2≤volume.real (D.criticalAllocatedBoundary kappa j) ∧
      (frontier (D.criticalAllocatedBoundary kappa j)).Finite) ∧
    (∀x : ℝ,(∑j : Fin N,(D.criticalAllocatedBoundary kappa j).indicator (fun _=>(1:ℝ)) x)≤40/kappa) := by
  let U := doubledInterval D.criticalRoot D.criticalRadius
  have hU (j : Fin N) : MeasurableSet (U j) := measurableSet_Ioo
  have hf (j : Fin N) : volume (U j)≠∞ := by rw [volume_doubledInterval];exact ENNReal.ofReal_ne_top
  have hmass := allocatedBoundary_large_mass D.finiteBands D.isClosed_finiteBands.measurableSet
    D.criticalRadius U hU hf hkappa D.criticalRadius_pos (D.critical_doubled_mass hkappa hden)
    (integrableOn_localMultiplicity D.criticalRadius U hU hf)
    (integral_localMultiplicity_le_twenty D.criticalRoot D.criticalRadius D.criticalRadius_pos
      D.criticalInner_pairwise_disjoint)
  refine ⟨fun j=>⟨(hmass j).1,(hmass j).2.1,(hmass j).2.2,?_⟩,?_⟩
  · exact D.finite_frontier_critical_allocatedBoundary (40/kappa) j
  · exact allocatedBoundary_overlap D.finiteBands D.criticalRadius U (div_pos (by norm_num) hkappa)

end Cantor.InverseSpectral.Realization.FiniteGapData

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators ENNReal

theorem exists_universal_actual_perron_allocation_constant :
    ∃a : ℝ,0<a ∧ ∀ (N : ℕ) (D : FiniteGapData N) (kappa : ℝ),0<kappa →
      (∀x∈D.finiteBands,∀r : ℝ,0<r →
        ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r))) →
      ∃R0 : ℝ,0<R0 ∧ ∀R : ℝ,R0≤R →
        (∀j : Fin N,∀z∈closedBall (D.criticalRoot j:ℂ) (D.criticalRadius j/2),
          a*kappa≤D.boundedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) z) ∧
        (∀p∈closure (D.boundedDenjoyDomain R),
          (∑j : Fin N,D.boundedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) p)≤40/kappa) := by
  obtain ⟨a,ha,hcircle⟩ := exists_perron_circle_lower_constant
  refine ⟨a,ha,?_⟩
  intro N D kappa hkappa hden
  obtain ⟨hprops,hoverlap⟩ := D.criticalAllocatedBoundary_properties hkappa hden
  choose Rj hRjp hRj using fun j : Fin N=>
    hcircle N D j (D.criticalAllocatedBoundary kappa j) (hprops j).2.2.2
      (hprops j).2.1 kappa hkappa (hprops j).2.2.1
  let R0 := 1+∑j : Fin N,max (Rj j) 0
  have hR0 : 0<R0 := by dsimp [R0];positivity
  refine ⟨R0,hR0,?_⟩
  intro R hR
  refine ⟨?_,?_⟩
  · intro j z hz
    have hsingle : max (Rj j) 0≤∑k : Fin N,max (Rj k) 0 :=
      Finset.single_le_sum (fun k _=>le_max_right _ _) (Finset.mem_univ j)
    have hRjR : Rj j≤R := (le_max_left _ _).trans (hsingle.trans (by dsimp [R0] at hR;linarith))
    exact hRj j R hRjR z hz
  · intro p hp
    exact D.boundedDenjoyPerron_sum_le R (D.criticalAllocatedBoundary kappa)
      (div_nonneg (by norm_num) hkappa.le) hoverlap hp

#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.criticalAllocatedBoundary_properties
#print axioms exists_universal_actual_perron_allocation_constant

end Cantor.InverseSpectral.HomogeneousPW
