module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasurePoint

/-! # Original hypotheses construct actual positive Dirichlet solutions

This reusable wrapper discharges the solver premise of the measure
comparisons from the original homogeneous unbounded closed spectral set.
It supplies genuine continuous bounded harmonic extensions, their exact
carrier traces and their actual limits at planar infinity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_positive_dirichlet_solutions {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (f : C(compactSpectrum E,ℝ)) (hf : ∀x,0 ≤ f x) :
    ∃W : BoundedDirichletInfinityWitness (compactSpectrum E) f, ∀z,0 ≤ W.extension z := by
  let kap : ℝ := min kappa 1
  have hkap : 0 < kap := lt_min hk (by norm_num)
  have hkap1 : kap ≤ 1 := min_le_right _ _
  have hd : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kap*r) ≤ volume (E ∩ Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  obtain ⟨enum,D,labels,ha,hb,c,hc,s,hs,hroot⟩ :=
    exists_actual_gap_critical_subsequence hmin hkap hd
  letI : CompactSpace (compactSpectrum E) :=
    isCompact_iff_compactSpace.mp (isCompact_compactSpectrum hE hmin)
  obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
    exists_actual_nonnegative_compact_dirichlet enum D labels ha hb hE hmin hU hkap hkap1 hd f hf
  have hbound (z : ℂ) : |H z| ≤ ‖f‖ := by
    rw [abs_of_nonneg (hHb z).1]
    exact (hHb z).2
  exact ⟨⟨H,hHc,⟨‖f‖,hbound⟩,hHh,htrace,L,hL⟩,fun z => (hHb z).1⟩

#print axioms actual_original_positive_dirichlet_solutions

end Cantor.InverseSpectral.DirectCauchy
