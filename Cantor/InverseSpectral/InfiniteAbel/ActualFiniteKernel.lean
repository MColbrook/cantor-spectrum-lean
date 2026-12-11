module

public import Cantor.InverseSpectral.InfiniteAbel.SourceFactorModulus

/-! # Actual finite source branches and their global squared moduli

Every global finite modulus is proved equal to the squared norm of the
literal finite source branch on the slit plane. Its continuity, global
bound and subharmonicity are instantiated from the genuine factor
proofs. The actual convergent source product supplies its limit there;
convergence through the other real gaps remains a separate theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators Classical

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def sourceFiniteKernel (n : ℕ) (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  ∏j∈Finset.range n,Complex.exp (d.sourceKernelTerm hE hmin hU j theta z)

def sourceFiniteSquare (n : ℕ) (theta : Divisors ℕ) (z : ℂ) : ℝ :=
  finiteKernelSquare E d.original (d.greenReference hE hmin hU)
    (fun j=>gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
    (fun j=>decide (0≤(theta j).sin)) n z

theorem sourceFiniteKernel_norm_sq (n : ℕ) (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    ‖d.sourceFiniteKernel hE hmin hU n theta z‖^2=d.sourceFiniteSquare hE hmin hU n theta z := by
  change ‖∏j∈Finset.range n,Complex.exp (d.sourceKernelTerm hE hmin hU j theta z)‖^2=_
  rw [norm_prod,←Finset.prod_pow]
  exact Finset.prod_congr rfl (fun j _=>d.sourceKernelTerm_norm_sq hE hmin hU j theta hz)

theorem tendsto_sourceFiniteKernel (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    Tendsto (fun n=>d.sourceFiniteKernel hE hmin hU n theta z) atTop
      (𝓝 (d.sourceKernelBranch hE hmin hU theta z)) :=
  (d.hasProd_sourceKernelBranch hE hmin hU hgap theta hz).tendsto_prod_nat

theorem tendsto_sourceFiniteSquare_on_slit (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    Tendsto (fun n=>d.sourceFiniteSquare hE hmin hU n theta z) atTop
      (𝓝 (‖d.sourceKernelBranch hE hmin hU theta z‖^2)) := by
  have ht := (d.tendsto_sourceFiniteKernel hE hmin hU hgap theta hz).norm.pow 2
  exact ht.congr' (Eventually.of_forall (fun n=>d.sourceFiniteKernel_norm_sq hE hmin hU n theta hz))

theorem continuous_sourceFiniteSquare (n : ℕ) (theta : Divisors ℕ) :
    Continuous (d.sourceFiniteSquare hE hmin hU n theta) := by
  apply continuous_finiteKernelSquare d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density
  intro j h
  exact (d.enumeration j).not_mem (d.greenReference_in_gap hE hmin hU j) h.2

theorem sourceFiniteSquare_nonneg (n : ℕ) (theta : Divisors ℕ) (z : ℂ) :
    0≤d.sourceFiniteSquare hE hmin hU n theta z := by
  apply finiteKernelSquare_nonneg
  · intro j
    exact (hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le
  · intro j
    exact (hmin.2 (d.enumeration j).left_mem).trans
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1

theorem exists_bound_sourceFiniteSquare (n : ℕ) (theta : Divisors ℕ) :
    ∃B : ℝ,0≤B ∧ ∀z,d.sourceFiniteSquare hE hmin hU n theta z≤B := by
  apply exists_bound_finiteKernelSquare d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density
  · intro j h
    exact (d.enumeration j).not_mem (d.greenReference_in_gap hE hmin hU j) h.2
  · intro j
    exact (hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le
  · intro j
    exact (hmin.2 (d.enumeration j).left_mem).trans
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1

theorem subharmonicOn_sourceFiniteSquare (n : ℕ) (theta : Divisors ℕ) :
    SubharmonicOn (d.sourceFiniteSquare hE hmin hU n theta) (realCarrier E)ᶜ := by
  apply subharmonicOn_finiteKernelSquare d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density
  · intro j h
    exact (d.enumeration j).not_mem (d.greenReference_in_gap hE hmin hU j) h.2
  · intro j
    exact (hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le
  · intro j
    exact (hmin.2 (d.enumeration j).left_mem).trans
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1

#print axioms sourceFiniteKernel_norm_sq
#print axioms tendsto_sourceFiniteKernel
#print axioms tendsto_sourceFiniteSquare_on_slit
#print axioms continuous_sourceFiniteSquare
#print axioms sourceFiniteSquare_nonneg
#print axioms exists_bound_sourceFiniteSquare
#print axioms subharmonicOn_sourceFiniteSquare

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
