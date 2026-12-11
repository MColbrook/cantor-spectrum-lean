module

public import Cantor.InverseSpectral.InfiniteAbel.GapHalfPeriod
public import Cantor.InverseSpectral.InfiniteAbel.GapCharacterIdentity
public import Cantor.InverseSpectral.InfiniteAbel.InfiniteAbelMap
public import Cantor.InverseSpectral.InfiniteAbel.ActualCorrectedAbelConvergence

/-! # Exact real other-gap half-periods

For a different gap, the carrier step plus the pole winding is exactly
one. Thus the real Green half-period equals the actual signed real
off-diagonal Abel term, without an integer ambiguity. The same-gap
half-period retains its explicit winding in the character circle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open scoped Topology

theorem signedGapArc_eq_sheetSign_mul (a b : ℝ) (f : ℝ→ℝ) (theta : Real.Angle) :
    signedGapArc a b f theta=realDivisorSheetSign theta*f (gapNode a b theta) := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  let t := AddCircle.equivIco (2*Real.pi) 0 theta
  have ht : (t : ℝ)∈Ico 0 (2*Real.pi) := by simpa only [zero_add] using t.property
  have htheta : ((t : ℝ) : Real.Angle)=theta := AddCircle.coe_equivIco
  rw [←htheta,signedGapArc_coe ht]
  have hsin := sin_nonneg_iff_le_pi_of_mem_period ht
  have hnode : gapNode a b ((t : ℝ) : Real.Angle)=realGapNode a b t := by
    simp only [gapNode,realGapNode,Real.Angle.cos_coe]
  simp only [signedGapPath,realDivisorSheetSign,Real.Angle.sin_coe,hnode,hsin]
  split_ifs <;> ring

theorem other_gap_step_plus_winding {E : Set ℝ} (enum : ℕ≃Cantor.MainAssembly.ComplementaryGap E)
    {k j : ℕ} (hj : j≠k) {r p : ℝ} (hr : r∈(enum k).carrier)
    (hp : p∈Icc (enum j).left (enum j).right) :
    (if (enum k).right≤(enum j).left then (1 : ℝ) else 0)+
      (if p<r then (1 : ℝ) else 0)-1=0 := by
  classical
  have hleft : (enum j).left≠(enum k).left := fun h=>
    hj (enum.injective (Cantor.MainAssembly.ComplementaryGap.left_injective h))
  rcases lt_or_gt_of_ne hleft with h | h
  · have hright : (enum j).right≤(enum k).left := by
      by_contra hn
      exact (enum j).not_mem ⟨h,lt_of_not_ge hn⟩ (enum k).left_mem
    rw [if_neg (by linarith [(enum k).left_lt_right]),if_pos (by linarith [hr.1,hp.2])]
    norm_num
  · have hright : (enum k).right≤(enum j).left := by
      by_contra hn
      exact (enum k).not_mem ⟨h,lt_of_not_ge hn⟩ (enum j).left_mem
    rw [if_pos hright,if_neg (by linarith [hr.2,hp.1])]
    norm_num

#print axioms signedGapArc_eq_sheetSign_mul
#print axioms other_gap_step_plus_winding

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def nodeGreenHalfPeriod (theta : Divisors ℕ) (k : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  realDivisorSheetSign (theta j)*
    (infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
      d.densityConstant_pos d.densityConstant_le_one d.density k
      (gapNode (d.enumeration j).left (d.enumeration j).right (theta j) : ℂ)+
      (if gapNode (d.enumeration j).left (d.enumeration j).right (theta j)<r then 1 else 0)-1)/2

theorem nodeGreenHalfPeriod_offDiagonal (theta : Divisors ℕ) {k j : ℕ} (hj : j≠k)
    {r : ℝ} (hr : r∈(d.enumeration k).carrier) :
    d.nodeGreenHalfPeriod hE hmin hU theta k r j=
      offDiagonalTerm (fun j=>(d.enumeration j).left) (fun j=>(d.enumeration j).right)
        (infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
          d.densityConstant_pos d.densityConstant_le_one d.density)
        (continuous_infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
          d.densityConstant_pos d.densityConstant_le_one d.density)
        (infiniteCoordinateFamily_offDiagonal hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
          d.densityConstant_pos d.densityConstant_le_one d.density) k j theta := by
  have hp := gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)
  have hstep := other_gap_step_plus_winding d.enumeration hj hr hp
  have htrace := infiniteCoordinateFamily_trace hE hmin hU d.enumeration d.original d.labels
    d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one d.density k
    (z := ((d.enumeration j).left : ℂ)) ⟨by simp,(d.enumeration j).left_mem⟩
  change _=signedGapArc (d.enumeration j).left (d.enumeration j).right
    (offDiagonalGapFunction (fun j=>(d.enumeration j).left)
      (infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
        d.densityConstant_pos d.densityConstant_le_one d.density) k j) (theta j)
  rw [signedGapArc_eq_sheetSign_mul]
  simp only [offDiagonalGapFunction,ite_eq_right hj]
  dsimp only [nodeGreenHalfPeriod]
  simp only [ofReal_re] at htrace
  rw [htrace]
  linear_combination realDivisorSheetSign (theta j)*hstep/2

#print axioms nodeGreenHalfPeriod_offDiagonal

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
