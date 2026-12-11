module

public import Cantor.InverseSpectral.InfiniteAbel.GapHalfPeriodReal

/-! # The actual infinite half-period is the literal Abel character

The off-diagonal real periods form the already proved Banach series.
Only the selected diagonal winding remains. This computes the full
infinite period in AddCircle 1 with the exact all-lower-endpoint origin.
No character equality or injectivity hypothesis is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def nodeOffDiagonalTerm (k j : ℕ) : Divisors ℕ →ᵇ ℝ :=
  offDiagonalTerm (fun j=>(d.enumeration j).left) (fun j=>(d.enumeration j).right)
    (infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
      d.densityConstant_pos d.densityConstant_le_one d.density)
    (continuous_infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
      d.densityConstant_pos d.densityConstant_le_one d.density)
    (infiniteCoordinateFamily_offDiagonal hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
      d.densityConstant_pos d.densityConstant_le_one d.density) k j

theorem summable_nodeOffDiagonalTerm (k : ℕ) : Summable (d.nodeOffDiagonalTerm hE hmin hU k) :=
  summable_actualInfiniteAbel_terms hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
    d.densityConstant_pos d.densityConstant_le_one d.density d.original_budget k

theorem nodeGreenHalfPeriod_decomposition (theta : Divisors ℕ) (k : ℕ) {r : ℝ}
    (hr : r∈(d.enumeration k).carrier) (j : ℕ) :
    d.nodeGreenHalfPeriod hE hmin hU theta k r j=
      d.nodeOffDiagonalTerm hE hmin hU k j theta+
        if j=k then d.nodeGreenHalfPeriod hE hmin hU theta k r k else 0 := by
  classical
  by_cases hj : j=k
  · subst j
    have hzero : d.nodeOffDiagonalTerm hE hmin hU k k=0 :=
      offDiagonalTerm_diagonal _ _ _ _ _ k
    simp [hzero]
  · simp only [ite_eq_right hj,add_zero]
    exact d.nodeGreenHalfPeriod_offDiagonal hE hmin hU theta hj hr

theorem nodeGreenHalfPeriod_sum (theta : Divisors ℕ) (k : ℕ) {r : ℝ}
    (hr : r∈(d.enumeration k).carrier) :
    Summable (d.nodeGreenHalfPeriod hE hmin hU theta k r) ∧
      (∑'j,d.nodeGreenHalfPeriod hE hmin hU theta k r j)=
        d.nodeGreenHalfPeriod hE hmin hU theta k r k+
          (∑'j,d.nodeOffDiagonalTerm hE hmin hU k j theta) := by
  classical
  have ho : Summable (fun j=>d.nodeOffDiagonalTerm hE hmin hU k j theta) :=
    (BoundedContinuousFunction.evalCLM ℝ theta).summable (d.summable_nodeOffDiagonalTerm hE hmin hU k)
  let single : ℕ→ℝ := fun j=>if j=k then d.nodeGreenHalfPeriod hE hmin hU theta k r k else 0
  have hs : Summable single := by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_singleton k).subset
    intro j hj
    by_contra hn
    have hne : j≠k := by simpa only [mem_singleton_iff] using hn
    exact hj (by simp only [single,ite_eq_right hne])
  have heq : d.nodeGreenHalfPeriod hE hmin hU theta k r=
      fun j=>d.nodeOffDiagonalTerm hE hmin hU k j theta+single j :=
    funext (d.nodeGreenHalfPeriod_decomposition hE hmin hU theta k hr)
  refine ⟨(ho.add hs).congr (fun j=>(congrFun heq j).symm),?_⟩
  have hsingle : (∑'j,single j)=d.nodeGreenHalfPeriod hE hmin hU theta k r k := by
    simp only [single,tsum_ite_eq]
  calc
    (∑'j,d.nodeGreenHalfPeriod hE hmin hU theta k r j)=
        ∑'j,(d.nodeOffDiagonalTerm hE hmin hU k j theta+single j) := tsum_congr (congrFun heq)
    _=(∑'j,d.nodeOffDiagonalTerm hE hmin hU k j theta)+(∑'j,single j) := ho.tsum_add hs
    _=d.nodeGreenHalfPeriod hE hmin hU theta k r k+(∑'j,d.nodeOffDiagonalTerm hE hmin hU k j theta) := by
      rw [hsingle,add_comm]

theorem nodeGreenHalfPeriod_sum_character (theta : Divisors ℕ) (k : ℕ) {r : ℝ}
    (hr : r∈(d.enumeration k).carrier) :
    (((if gapNode (d.enumeration k).left (d.enumeration k).right (theta k)<r then (1 : ℝ) else 0)/2+
      (∑'j,d.nodeGreenHalfPeriod hE hmin hU theta k r j)-1/2 : ℝ) : AddCircle (1 : ℝ))=
      d.originalAbelMap hE hmin hU theta k := by
  have hsum := (d.nodeGreenHalfPeriod_sum hE hmin hU theta k hr).2
  have hleft : infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels
      d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one d.density k
      ((d.enumeration k).left : ℂ)=0 := by
    rw [infiniteCoordinateFamily_trace hE hmin hU d.enumeration d.original d.labels
      d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one d.density k
      ⟨by simp,(d.enumeration k).left_mem⟩]
    simp only [ofReal_re,ite_eq_right (not_le_of_gt (d.enumeration k).left_lt_right)]
  have hgap := gapHalfCirclePeriod_eq_contribution
    (a := (d.enumeration k).left) (b := (d.enumeration k).right)
    (omega := fun x=>infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels
      d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one d.density k (x : ℂ))
    (m := (0 : ℤ)) (n := (1 : ℤ)) (r := r) (by simpa only [Int.cast_zero] using hleft) (theta k)
  have hcalc : (if gapNode (d.enumeration k).left (d.enumeration k).right (theta k)<r then (1 : ℝ) else 0)/2+
      d.nodeGreenHalfPeriod hE hmin hU theta k r k-1/2=
      gapHalfCirclePeriod (d.enumeration k).left (d.enumeration k).right
        (fun x=>infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels
          d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one d.density k (x : ℂ))
        r (theta k)-(1-0)/2 := by
    dsimp only [nodeGreenHalfPeriod,gapHalfCirclePeriod]
    ring
  rw [hsum]
  have rearrange (q v s : ℝ) : q/2+(v+s)-1/2=(q/2+v-1/2)+s := by ring
  rw [rearrange,hcalc,AddCircle.coe_add]
  simp only [hleft,sub_zero] at hgap
  simp only [sub_zero]
  rw [hgap]
  change _=gapCircleContribution _ _ _ 1 (theta k)+_
  congr 1
  have ho := d.summable_nodeOffDiagonalTerm hE hmin hU k
  exact congrArg (fun x : ℝ=>(x : AddCircle (1 : ℝ)))
    ((BoundedContinuousFunction.evalCLM ℝ theta).map_tsum ho).symm

#print axioms summable_nodeOffDiagonalTerm
#print axioms nodeGreenHalfPeriod_decomposition
#print axioms nodeGreenHalfPeriod_sum
#print axioms nodeGreenHalfPeriod_sum_character

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
