module

public import Cantor.InverseSpectral.InfiniteAbel.DivisorNodeDiscreteness
public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Basic
public import TauCeti.Topology.Codiscrete

/-! # The actual open evaluation domain with its two divisor node sets removed -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

variable {E : Set ℝ} (d : OriginalCorrectedData E)

def evaluationNodes (theta psi : Divisors ℕ) : Set ℂ :=
  Set.range (fun j=>(d.compactDivisorNode theta j : ℂ))∪
    Set.range (fun j=>(d.compactDivisorNode psi j : ℂ))

def evaluationNodeDomain (theta psi : Divisors ℕ) : Set ℂ :=
  (realCarrier (compactSpectrum E))ᶜ\d.evaluationNodes theta psi

theorem evaluationNodes_subset_real (theta psi : Divisors ℕ) :
    d.evaluationNodes theta psi⊆{z : ℂ|z.im=0} := by
  intro z hz
  rcases hz with ⟨j,rfl⟩|⟨j,rfl⟩ <;> exact ofReal_im _

theorem evaluationNodes_compl_mem_codiscreteWithin (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (theta psi : Divisors ℕ) :
    (d.evaluationNodes theta psi)ᶜ∈codiscreteWithin (realCarrier (compactSpectrum E))ᶜ := by
  have htheta := compact_gap_nodes_compl_mem_codiscreteWithin hE hmin hU d.enumeration
    (fun j=>gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
    (fun j=>gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j))
  have hpsi := compact_gap_nodes_compl_mem_codiscreteWithin hE hmin hU d.enumeration
    (fun j=>gapNode (d.enumeration j).left (d.enumeration j).right (psi j))
    (fun j=>gapNode_mem_Icc (d.enumeration j).left_lt_right.le (psi j))
  simpa only [evaluationNodes,compactDivisorNode,compl_union] using inter_mem htheta hpsi

theorem isOpen_evaluationNodeDomain (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (theta psi : Divisors ℕ) : IsOpen (d.evaluationNodeDomain theta psi) :=
  ((isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl).sdiff_of_compl_mem_codiscreteWithin
    (d.evaluationNodes_compl_mem_codiscreteWithin hE hmin hU theta psi)

theorem nonreal_mem_evaluationNodeDomain (theta psi : Divisors ℕ) {w : ℂ} (hw : w.im≠0) :
    w∈d.evaluationNodeDomain theta psi :=
  ⟨fun h=>hw h.1,fun h=>hw (d.evaluationNodes_subset_real theta psi h)⟩

theorem evaluationSourceDomain_subset_nodeDomain (hmin : IsLeast E 0) (theta psi : Divisors ℕ) :
    evaluationSourceDomain⊆d.evaluationNodeDomain theta psi := by
  intro w hw
  refine ⟨evaluationSourceDomain_subset_resolvent hmin hw,?_⟩
  rintro (⟨j,hj⟩|⟨j,hj⟩)
  · apply hw.2
    rw [←hj]
    change kelvinCoordinate (spectralCompactification _ : ℂ)∈realRay 0
    rw [kelvinCoordinate_compactification]
    exact ⟨by simp,(hmin.2 (d.enumeration j).left_mem).trans
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1⟩
  · apply hw.2
    rw [←hj]
    change kelvinCoordinate (spectralCompactification _ : ℂ)∈realRay 0
    rw [kelvinCoordinate_compactification]
    exact ⟨by simp,(hmin.2 (d.enumeration j).left_mem).trans
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (psi j)).1⟩

#print axioms evaluationNodes_subset_real
#print axioms evaluationNodes_compl_mem_codiscreteWithin
#print axioms isOpen_evaluationNodeDomain
#print axioms nonreal_mem_evaluationNodeDomain
#print axioms evaluationSourceDomain_subset_nodeDomain

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
