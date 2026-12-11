module

public import Cantor.InverseSpectral.DirectCauchy.AEMaximum.LowerBoundaryDatum

/-! # Actual harmonic integration for any actual original measure family

The original Dirichlet construction and compact-uniform measure comparison
discharge every solver and domination premise for the literal boundary
integral. The result applies to any actual infinity measure and any
actual point-measure family, rather than a newly selected replacement.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_boundary_harmonic_integral {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (nu : Measure (compactSpectrum E))
    (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {f : compactSpectrum E→ℝ} (hf : Integrable f nu) :
    HarmonicOnNhd (boundaryHarmonicIntegral mu f) (realCarrier (compactSpectrum E))ᶜ ∧
      (∀p∈(realCarrier (compactSpectrum E))ᶜ,Integrable f (mu p)) ∧
      ((∀ᵐx∂nu,0≤f x) → ∀p∈(realCarrier (compactSpectrum E))ᶜ,
        0≤boundaryHarmonicIntegral mu f p) := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  obtain ⟨enum,D,labels,ha,hb,c,hc,s,hs,hroot⟩ :=
    exists_actual_gap_critical_subsequence hmin hkap hd
  letI : CompactSpace (compactSpectrum E) :=
    isCompact_iff_compactSpace.mp (isCompact_compactSpectrum hE hmin)
  letI : nu.Regular := hnu.2.1
  have hsolve (g : C(compactSpectrum E,ℝ)) :
      Nonempty (BoundedDirichletInfinityWitness (compactSpectrum E) g) := by
    obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
      exists_actual_norm_bounded_compact_dirichlet enum D labels ha hb hE hmin hU hkap hkap1 hd g
    exact ⟨⟨H,hHc,⟨‖g‖,hHb⟩,hHh,htrace,L,hL⟩⟩
  have hpositive := actual_original_positive_dirichlet_solutions hE hmin hU hk hden
  have hdom (S : Set ℂ) (hS : IsCompact S) (hSK : S⊆(realCarrier (compactSpectrum E))ᶜ) :
      ∃C : ℝ,0≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu := by
    obtain ⟨C,hC,hbound⟩ := harmonic_measures_compact_infinity_comparable
      (isClosed_compactSpectrum hE hmin) (compactSpectrum_subset_unit_interval hmin)
      hpositive hS hSK hmu hnu
    exact ⟨C,zero_le_one.trans hC,fun p hp => (hbound p hp).1⟩
  exact ⟨harmonic_boundary_integral_of_actual_measures hmu hdom
      (isClosed_compactSpectrum hE hmin) hsolve hf,
    fun p hp => integrable_boundary_datum_at_point hdom hf hp,
    fun hpos p hp => boundary_harmonic_integral_nonneg hdom hpos hp⟩

#print axioms actual_original_boundary_harmonic_integral

end Cantor.InverseSpectral.DirectCauchy
