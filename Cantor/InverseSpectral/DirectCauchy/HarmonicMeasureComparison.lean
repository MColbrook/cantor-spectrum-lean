module

public import Cantor.InverseSpectral.DirectCauchy.PointInfinityHarnack
public import Cantor.InverseSpectral.DirectCauchy.CompactMeasureDomination

/-! # Actual point and infinity harmonic measures dominate each other

The comparison constants depend on the interior point and the actual
carrier, but not on the continuous boundary datum. Actual positive
Dirichlet solutions, the proved Harnack comparison and the canonical
continuous-test measure criterion give both measure inequalities.
The final existence theorem constructs all measures and all positive
solutions from the original homogeneous half-line set assumptions.
No density, A1, Hardy, or direct Cauchy theorem is asserted here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem harmonic_measures_point_infinity_comparable {K : Set ℝ} [CompactSpace K]
    (hK : IsClosed K) (hK01 : K⊆Icc 0 1)
    (hpositive : ∀f : C(K,ℝ),0≤f →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    {p : ℂ} (hp : p∈(realCarrier K)ᶜ) {mu nu : Measure K}
    (hmu : IsHarmonicMeasureAtPoint K p mu) (hnu : IsHarmonicMeasureAtInfinity K nu) :
    ∃C : ℝ,1≤C ∧ mu≤ENNReal.ofReal C•nu ∧ nu≤ENNReal.ofReal C•mu ∧
      mu≪nu ∧ nu≪mu := by
  letI : mu.Regular := hmu.2.1
  letI : nu.Regular := hnu.2.1
  obtain ⟨C,hC,hbound⟩ := exists_point_infinity_harnack_on_unit_carrier hK hK01 hp
  have hC0 : 0≤C := zero_le_one.trans hC
  have hleft : mu≤ENNReal.ofReal C•nu := by
    apply compact_measure_le_smul_of_continuous_integral_le hC0
    intro f hf
    obtain ⟨W,hW⟩ := hpositive f hf
    rw [hmu.2.2 f W,hnu.2.2 f W]
    exact (hbound W.extension W.value W.harmonic hW W.limit).1
  have hright : nu≤ENNReal.ofReal C•mu := by
    apply compact_measure_le_smul_of_continuous_integral_le hC0
    intro f hf
    obtain ⟨W,hW⟩ := hpositive f hf
    rw [hmu.2.2 f W,hnu.2.2 f W]
    exact (hbound W.extension W.value W.harmonic hW W.limit).2
  exact ⟨C,hC,hleft,hright,Measure.absolutelyContinuous_of_le_smul hleft,
    Measure.absolutelyContinuous_of_le_smul hright⟩

theorem exists_actual_homogeneous_harmonic_kernel {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    ∃nu : Measure (compactSpectrum E),∃mu : ℂ→Measure (compactSpectrum E),
      IsHarmonicMeasureAtInfinity (compactSpectrum E) nu ∧
      (∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) ∧
      ∀p∈(realCarrier (compactSpectrum E))ᶜ,∃C : ℝ,1≤C ∧
        mu p≤ENNReal.ofReal C•nu ∧ nu≤ENNReal.ofReal C•mu p ∧
        mu p≪nu ∧ nu≪mu p := by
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
  obtain ⟨nu,hnu⟩ := exists_actual_original_compact_harmonic_measure
    enum D labels ha hb hE hmin hU hkap hkap1 hd
  have hpoint (p : ℂ) : ∃mu : Measure (compactSpectrum E),
      IsHarmonicMeasureAtPoint (compactSpectrum E) p mu :=
    exists_actual_original_compact_point_harmonic_measure
      enum D labels ha hb hE hmin hU hkap hkap1 hd p
  choose mu hmu using hpoint
  have hpositive (f : C(compactSpectrum E,ℝ)) (hf : 0≤f) :
      ∃W : BoundedDirichletInfinityWitness (compactSpectrum E) f,∀z,0≤W.extension z := by
    obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
      exists_actual_nonnegative_compact_dirichlet enum D labels ha hb hE hmin hU hkap hkap1 hd f hf
    have hbound (z : ℂ) : |H z|≤‖f‖ := by rw [abs_of_nonneg (hHb z).1];exact (hHb z).2
    exact ⟨⟨H,hHc,⟨‖f‖,hbound⟩,hHh,htrace,L,hL⟩,fun z => (hHb z).1⟩
  refine ⟨nu,mu,hnu,hmu,?_⟩
  intro p hp
  exact harmonic_measures_point_infinity_comparable (isClosed_compactSpectrum hE hmin)
    (compactSpectrum_subset_unit_interval hmin) hpositive hp (hmu p) hnu

#print axioms harmonic_measures_point_infinity_comparable
#print axioms exists_actual_homogeneous_harmonic_kernel

end Cantor.InverseSpectral.DirectCauchy
