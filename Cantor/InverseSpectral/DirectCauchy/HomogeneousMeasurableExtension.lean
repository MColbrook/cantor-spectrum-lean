module

public import Cantor.InverseSpectral.DirectCauchy.MeasurableHarmonicExtension

/-! # Constructed harmonic extension of actual L1 data for the paper's carrier

Only the original homogeneous half-line set assumptions occur in this
existence theorem. It constructs actual point and infinity harmonic
measures, proves their domination uniformly on every compact interior
set, and proves that integration of every actual L1 boundary datum is
harmonic in the actual carrier complement. Every Dirichlet solution and
every measure-comparison premise is discharged internally.

This is an interior extension theorem. Nontangential traces, maximal
estimates and the direct Cauchy theorem remain separate obligations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem exists_actual_homogeneous_L1_harmonic_extension {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    ∃nu : Measure (compactSpectrum E),∃mu : ℂ→Measure (compactSpectrum E),
      IsHarmonicMeasureAtInfinity (compactSpectrum E) nu ∧
      (∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) ∧
      (∀S : Set ℂ,IsCompact S → S⊆(realCarrier (compactSpectrum E))ᶜ →
        ∃C : ℝ,1≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu ∧ nu≤ENNReal.ofReal C•mu p) ∧
      ∀g : compactSpectrum E→ℝ,Integrable g nu →
        HarmonicOnNhd (boundaryHarmonicIntegral mu g) (realCarrier (compactSpectrum E))ᶜ ∧
        (∀p∈(realCarrier (compactSpectrum E))ᶜ,Integrable g (mu p)) ∧
        ((∀ᵐx∂nu,0≤g x) → ∀p∈(realCarrier (compactSpectrum E))ᶜ,
          0≤boundaryHarmonicIntegral mu g p) := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk (by norm_num)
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
  obtain ⟨nu,mu,hnu,hmu,hpoint⟩ := exists_actual_homogeneous_harmonic_kernel hE hmin hU hk hden
  letI : nu.Regular := hnu.2.1
  have hsolve (f : C(compactSpectrum E,ℝ)) :
      Nonempty (BoundedDirichletInfinityWitness (compactSpectrum E) f) := by
    obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
      exists_actual_norm_bounded_compact_dirichlet enum D labels ha hb hE hmin hU hkap hkap1 hd f
    exact ⟨⟨H,hHc,⟨‖f‖,hHb⟩,hHh,htrace,L,hL⟩⟩
  have hpositive (f : C(compactSpectrum E,ℝ)) (hf : 0≤f) :
      ∃W : BoundedDirichletInfinityWitness (compactSpectrum E) f,∀z,0≤W.extension z := by
    obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
      exists_actual_nonnegative_compact_dirichlet enum D labels ha hb hE hmin hU hkap hkap1 hd f hf
    have hbound (z : ℂ) : |H z|≤‖f‖ := by rw [abs_of_nonneg (hHb z).1];exact (hHb z).2
    exact ⟨⟨H,hHc,⟨‖f‖,hbound⟩,hHh,htrace,L,hL⟩,fun z => (hHb z).1⟩
  have hcompact (S : Set ℂ) (hS : IsCompact S) (hSK : S⊆(realCarrier (compactSpectrum E))ᶜ) :
      ∃C : ℝ,1≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu ∧ nu≤ENNReal.ofReal C•mu p :=
    harmonic_measures_compact_infinity_comparable (isClosed_compactSpectrum hE hmin)
      (compactSpectrum_subset_unit_interval hmin) hpositive hS hSK hmu hnu
  have hdom (S : Set ℂ) (hS : IsCompact S) (hSK : S⊆(realCarrier (compactSpectrum E))ᶜ) :
      ∃C : ℝ,0≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu := by
    obtain ⟨C,hC,hbound⟩ := hcompact S hS hSK
    exact ⟨C,zero_le_one.trans hC,fun p hp => (hbound p hp).1⟩
  refine ⟨nu,mu,hnu,hmu,hcompact,?_⟩
  intro g hg
  refine ⟨harmonic_boundary_integral_of_actual_measures hmu hdom
    (isClosed_compactSpectrum hE hmin) hsolve hg,?_,?_⟩
  · intro p hp
    exact integrable_boundary_datum_at_point hdom hg hp
  · intro hg0 p hp
    exact boundary_harmonic_integral_nonneg hdom hg0 hp

#print axioms exists_actual_homogeneous_L1_harmonic_extension

end Cantor.InverseSpectral.DirectCauchy
