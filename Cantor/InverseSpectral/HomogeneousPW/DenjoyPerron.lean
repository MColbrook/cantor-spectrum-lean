module

public import Cantor.InverseSpectral.HomogeneousPW.DenjoyBarriers

/-! # Actual bounded Denjoy Perron functions for real boundary allocations

These are the canonical Perron solutions of the literal boundary
indicators. Harmonicity, positivity, the bound one and the finite-overlap
budget are proved for the actual finite Denjoy domains; no regularity or
harmonic-measure-representation hypothesis is added to their conclusions.
Boundary identification with Poisson data is separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open scoped Topology BigOperators

def realBoundarySet (A : Set ℝ) : Set ℂ := {z | z.im=0 ∧ z.re∈A}

theorem indicator_bddAbove (Ω A : Set ℂ) :
    BddAbove ((A.indicator (fun _=>(1:ℝ))) '' frontier Ω) := by
  classical
  refine ⟨1,?_⟩
  rintro y ⟨z,hz,rfl⟩
  change (A.indicator (fun _=>(1:ℝ))) z≤1
  simp only [Set.indicator_apply]
  split_ifs <;> norm_num

theorem zero_mem_indicator_perronFamily (Ω A : Set ℂ) :
    (fun _=>(0:ℝ))∈perronFamily Ω (A.indicator (fun _=>1)) := by
  rw [mem_perronFamily]
  exact ⟨(harmonicOnNhd_const 0).subharmonicOn,continuousOn_const,
    fun z _=>Set.indicator_nonneg (fun _ _=>zero_le_one) z⟩

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def boundedDenjoyPerron (R : ℝ) (A : Set ℝ) : ℂ→ℝ :=
  perronSolution (D.boundedDenjoyDomain R) ((realBoundarySet A).indicator (fun _=>1))

theorem boundedDenjoyPerron_harmonic (R : ℝ) (A : Set ℝ) :
    HarmonicOnNhd (D.boundedDenjoyPerron R A) (D.boundedDenjoyDomain R) :=
  harmonicOnNhd_perronSolution (D.isOpen_boundedDenjoyDomain R)
    (D.isBounded_boundedDenjoyDomain R) (indicator_bddAbove _ _)
    ⟨_,zero_mem_indicator_perronFamily _ _⟩

theorem boundedDenjoyPerron_nonneg (R : ℝ) (A : Set ℝ) {z : ℂ}
    (hz : z∈closure (D.boundedDenjoyDomain R)) : 0≤D.boundedDenjoyPerron R A z :=
  le_perronSolution (D.isOpen_boundedDenjoyDomain R) (D.isBounded_boundedDenjoyDomain R)
    (indicator_bddAbove _ _) (zero_mem_indicator_perronFamily _ _) hz

theorem boundedDenjoyPerron_le_one (R : ℝ) (A : Set ℝ) {z : ℂ}
    (hz : z∈closure (D.boundedDenjoyDomain R)) : D.boundedDenjoyPerron R A z≤1 := by
  classical
  apply perronSolution_le (D.isOpen_boundedDenjoyDomain R) (D.isBounded_boundedDenjoyDomain R)
    ⟨_,zero_mem_indicator_perronFamily _ _⟩ ?_ hz
  intro y _
  change ((realBoundarySet A).indicator (fun _=>(1:ℝ))) y≤1
  simp only [Set.indicator_apply]
  split_ifs <;> norm_num

theorem boundedDenjoyPerron_sum_le {J : Type*} [Fintype J] (R : ℝ) (A : J→Set ℝ)
    {L : ℝ} (hL : 0≤L)
    (hoverlap : ∀x : ℝ,(∑j,(A j).indicator (fun _=>(1:ℝ)) x)≤L)
    {z : ℂ} (hz : z∈closure (D.boundedDenjoyDomain R)) :
    (∑j,D.boundedDenjoyPerron R (A j) z)≤L := by
  classical
  apply perron_indicator_budget (D.isOpen_boundedDenjoyDomain R)
    (D.isBounded_boundedDenjoyDomain R) (D.boundedDenjoyDomain_barriers R)
      (fun j=>realBoundarySet (A j)) ?_ hz
  intro y _
  by_cases hy : y.im=0
  · simpa only [realBoundarySet,Set.indicator_apply,Set.mem_ofPred_eq,hy,true_and] using hoverlap y.re
  · simpa only [realBoundarySet,Set.indicator_apply,Set.mem_ofPred_eq,hy,false_and,ite_false,
      Finset.sum_const_zero] using hL

#print axioms boundedDenjoyPerron_harmonic
#print axioms boundedDenjoyPerron_nonneg
#print axioms boundedDenjoyPerron_le_one
#print axioms boundedDenjoyPerron_sum_le

end Cantor.InverseSpectral.Realization.FiniteGapData
