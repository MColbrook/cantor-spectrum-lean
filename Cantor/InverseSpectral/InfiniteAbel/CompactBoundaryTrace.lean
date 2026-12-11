module

public import Cantor.InverseSpectral.InfiniteAbel.CompactBoundaryWeights
public import Cantor.InverseSpectral.InfiniteAbel.ActualFiniteKernel

/-! # Exact carrier trace after reciprocal compactification

The full physical carrier value of each actual squared kernel modulus
equals its compact rational boundary weight. This includes divisor nodes
at spectral endpoints and is independent of the chosen sheet.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

theorem compact_boundary_ratio {s x c : ℝ} (hs : 0≤s) (hx : 0≤x) (hc : 0≤c) (hsc : s≠c) :
    (spectralCompactification s-spectralCompactification x)/
      (spectralCompactification s-spectralCompactification c)=((c+1)/(x+1))*(s-x)/(s-c) := by
  have hs1 : s+1≠0 := by linarith
  have hx1 : x+1≠0 := by linarith
  have hc1 : c+1≠0 := by linarith
  have hsc' : s-c≠0 := sub_ne_zero.mpr hsc
  have hX : spectralCompactification s-spectralCompactification x=
      (x-s)/((s+1)*(x+1)) := by
    simp only [spectralCompactification]
    field_simp [hs1,hx1]
    ring
  have hC : spectralCompactification s-spectralCompactification c=
      (c-s)/((s+1)*(c+1)) := by
    simp only [spectralCompactification]
    field_simp [hs1,hc1]
    ring
  rw [hX,hC]
  field_simp [hs1,hx1,hc1,hsc',sub_ne_zero.mpr hsc.symm]
  <;> ring

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators Classical

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem sourceFactorSquare_on_compact_boundary (j : ℕ) (theta : Divisors ℕ) {s : ℝ} (hs : s∈E) :
    kernelFactorSquare E d.original (d.greenReference hE hmin hU j)
      (gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
      (decide (0≤(theta j).sin)) (s : ℂ)=
    d.compactBoundaryFactor hE hmin hU j theta
      ⟨spectralCompactification s,Or.inr ⟨s,hs,rfl⟩⟩ := by
  let c := d.greenReference hE hmin hU j
  let x := gapNode (d.enumeration j).left (d.enumeration j).right (theta j)
  have hc := d.greenReference_in_gap hE hmin hU j
  have hx := gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)
  have hsc : s≠c := by
    intro h
    apply (d.enumeration j).not_mem hc
    change c∈E
    exact h ▸ hs
  have hcΩ : (c : ℂ)∈(realCarrier E)ᶜ := fun h=>(d.enumeration j).not_mem hc h.2
  rw [kernelFactorSquare_on_carrier d.enumeration d.original d.labels d.original_left d.original_right hmin hcΩ _ hs]
  have hnon : 0≤(s-x)/(s-c) := gap_boundary_ratio_nonneg (d.enumeration j) hc hx hs
  have hAbs : ‖(s : ℂ)-(x : ℂ)‖/‖(s : ℂ)-(c : ℂ)‖=(s-x)/(s-c) := by
    simp only [←ofReal_sub,norm_real,Real.norm_eq_abs,←abs_div,abs_of_nonneg hnon]
  change ((c+1)/(x+1))*‖(s : ℂ)-(x : ℂ)‖/‖(s : ℂ)-(c : ℂ)‖=
    (spectralCompactification s-spectralCompactification x)/(spectralCompactification s-spectralCompactification c)
  rw [mul_div_assoc,hAbs,compact_boundary_ratio (hmin.2 hs)
    ((hmin.2 (d.enumeration j).left_mem).trans hx.1)
    ((hmin.2 (d.enumeration j).left_mem).trans hc.1.le) hsc]
  ring

theorem sourceFiniteSquare_on_compact_boundary (n : ℕ) (theta : Divisors ℕ) {s : ℝ} (hs : s∈E) :
    d.sourceFiniteSquare hE hmin hU n theta (s : ℂ)=
      d.compactBoundaryWeight hE hmin hU n theta
        ⟨spectralCompactification s,Or.inr ⟨s,hs,rfl⟩⟩ := by
  change (∏j∈Finset.range n,kernelFactorSquare E d.original (d.greenReference hE hmin hU j)
    (gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
    (decide (0≤(theta j).sin)) (s : ℂ))=_
  simp only [compactBoundaryWeight,ContinuousMap.prod_apply]
  exact Finset.prod_congr rfl (fun j _=>d.sourceFactorSquare_on_compact_boundary hE hmin hU j theta hs)

#print axioms Cantor.InverseSpectral.InfiniteAbel.compact_boundary_ratio
#print axioms sourceFactorSquare_on_compact_boundary
#print axioms sourceFiniteSquare_on_compact_boundary

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
