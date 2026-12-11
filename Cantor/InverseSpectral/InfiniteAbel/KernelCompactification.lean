module

public import Cantor.InverseSpectral.InfiniteAbel.GreenRationalSeries
public import Cantor.InverseSpectral.InfiniteAbel.ActualDivisorCauchy

/-! # Exact source rational factors under reciprocal coordinates

The physical normalization at -1 is precisely the compactified ratio
(w-xCompact)/(w-cCompact). The identity is proved algebraically, then
the actual convergent product identifies the source branch factor with
the literal product in the genuine probability Cauchy theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.InverseSpectral.DirectCauchy
open scoped Topology

theorem exp_normalizedNodeLog_eq_compact_ratio {x c : ℝ} (hx : 0≤x) (hc : 0≤c)
    {z : ℂ} (hz : z∉realRay 0) (hz1 : z≠-1) :
    Complex.exp (normalizedNodeLog x c z)=
      ((z+1)⁻¹-(spectralCompactification x : ℂ))/((z+1)⁻¹-(spectralCompactification c : ℂ)) := by
  have hx1 : (x : ℂ)+1≠0 := by exact_mod_cast (by linarith : x+1≠0)
  have hc1 : (c : ℂ)+1≠0 := by exact_mod_cast (by linarith : c+1≠0)
  have hzsum : z+1≠0 := by intro h;apply hz1;linear_combination h
  have hcz : (c : ℂ)-z≠0 := Complex.slitPlane_ne_zero (node_sub_mem_slitPlane hz hc)
  have hxEq : (z+1)⁻¹-(spectralCompactification x : ℂ)=
      ((x : ℂ)-z)/((z+1)*((x : ℂ)+1)) := by
    simp only [spectralCompactification,ofReal_inv,ofReal_add,ofReal_one]
    field_simp [hx1,hzsum]
    ring
  have hcEq : (z+1)⁻¹-(spectralCompactification c : ℂ)=
      ((c : ℂ)-z)/((z+1)*((c : ℂ)+1)) := by
    simp only [spectralCompactification,ofReal_inv,ofReal_add,ofReal_one]
    field_simp [hc1,hzsum]
    ring
  rw [exp_normalizedNodeLog hx hc hz,hxEq,hcEq]
  field_simp [hx1,hc1,hzsum,hcz]

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem greenRationalProduct_eq_compact_product
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta : Divisors ℕ)
    {z : ℂ} (hz : z∉realRay 0) (hz1 : z≠-1) :
    d.greenRationalProduct hE hmin hU theta z=
      ∏'j,((z+1)⁻¹-(spectralCompactification (gapNode (d.enumeration j).left (d.enumeration j).right (theta j)) : ℂ))/
        ((z+1)⁻¹-(spectralCompactification (d.greenReference hE hmin hU j) : ℂ)) := by
  have hp := d.hasProd_greenRationalProduct hE hmin hU hgap theta hz
  have heq (j : ℕ) : Complex.exp (d.greenRationalTerm hE hmin hU j theta z)=
      ((z+1)⁻¹-(spectralCompactification (gapNode (d.enumeration j).left (d.enumeration j).right (theta j)) : ℂ))/
        ((z+1)⁻¹-(spectralCompactification (d.greenReference hE hmin hU j) : ℂ)) :=
    exp_normalizedNodeLog_eq_compact_ratio
      ((hmin.2 (d.enumeration j).left_mem).trans (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1)
      ((hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le) hz hz1
  exact (hp.congr_fun (fun j=>(heq j).symm)).tprod_eq.symm

#print axioms Cantor.InverseSpectral.InfiniteAbel.exp_normalizedNodeLog_eq_compact_ratio
#print axioms greenRationalProduct_eq_compact_product

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
