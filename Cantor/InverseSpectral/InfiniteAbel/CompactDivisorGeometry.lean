module

public import Cantor.InverseSpectral.InfiniteAbel.ActualGreenReferenceData
public import Cantor.InverseSpectral.InfiniteAbel.CompactGap

/-! # Exact compactified divisor nodes and summable displacements

Reciprocal coordinates reverse each genuine gap, retain its endpoints,
and are nonexpansive on the physical nonnegative axis. Thus the original
summable physical gap lengths control the actual compact divisor
displacements needed by the genuine probability Cauchy construction.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem mem_closed_compactified_gap {E : Set ℝ} (hmin : IsLeast E 0) (g : ComplementaryGap E)
    {x : ℝ} (hx : x∈Icc g.left g.right) :
    spectralCompactification x∈Icc (spectralCompactification g.right) (spectralCompactification g.left) := by
  have ha0 : 0≤g.left := hmin.2 g.left_mem
  have hb0 : 0≤g.right := hmin.2 g.right_mem
  have hx0 : 0≤x := ha0.trans hx.1
  simp only [spectralCompactification,inv_eq_one_div]
  constructor
  · apply (div_le_div_iff₀ (by linarith : 0<g.right+1) (by linarith : 0<x+1)).mpr
    linarith [hx.2]
  · apply (div_le_div_iff₀ (by linarith : 0<x+1) (by linarith : 0<g.left+1)).mpr
    linarith [hx.1]

theorem abs_spectralCompactification_sub_le {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |spectralCompactification x-spectralCompactification y|≤|x-y| := by
  have hx1 : 0<x+1 := by linarith
  have hy1 : 0<y+1 := by linarith
  have hd : 1≤(x+1)*(y+1) := by nlinarith
  have heq : spectralCompactification x-spectralCompactification y=(y-x)/((x+1)*(y+1)) := by
    dsimp only [spectralCompactification]
    field_simp
    ring
  rw [heq,abs_div,abs_of_pos (mul_pos hx1 hy1),abs_sub_comm,div_le_iff₀ (mul_pos hx1 hy1)]
  nlinarith [abs_nonneg (x-y)]

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem summable_compact_divisor_displacements
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta : Divisors ℕ) :
    Summable (fun j=>|spectralCompactification (d.greenReference hE hmin hU j)-
      spectralCompactification (gapNode (d.enumeration j).left (d.enumeration j).right (theta j))|) := by
  apply (hgap.comp_injective d.enumeration.injective).of_nonneg_of_le (fun _=>abs_nonneg _)
  intro j
  have hc := d.greenReference_in_gap hE hmin hU j
  have hx := gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)
  have hc0 : 0≤d.greenReference hE hmin hU j := (hmin.2 (d.enumeration j).left_mem).trans hc.1.le
  have hx0 := (hmin.2 (d.enumeration j).left_mem).trans hx.1
  apply (abs_spectralCompactification_sub_le hc0 hx0).trans
  rw [abs_le]
  dsimp only [ComplementaryGap.width,Function.comp_def]
  constructor <;> linarith [hc.1,hc.2,hx.1,hx.2]

#print axioms Cantor.InverseSpectral.InfiniteAbel.mem_closed_compactified_gap
#print axioms Cantor.InverseSpectral.InfiniteAbel.abs_spectralCompactification_sub_le
#print axioms summable_compact_divisor_displacements

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
