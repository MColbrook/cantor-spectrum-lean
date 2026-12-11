module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureComparison
public import Cantor.InverseSpectral.DirectCauchy.CompactInfinityHarnack

/-! # Harmonic measure domination uniform on compact interior sets

This is the actual compact-set form of the point/infinity comparison.
It uses the same positive Dirichlet solutions, and its single constant
works for every point of the selected compact set. In particular it
supplies the local uniform integral bounds needed to extend harmonic
boundary evaluation from continuous data to actual integrable data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem harmonic_measures_compact_infinity_comparable {K : Set ℝ} [CompactSpace K]
    (hK : IsClosed K) (hK01 : K⊆Icc 0 1)
    (hpositive : ∀f : C(K,ℝ),0≤f →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    {S : Set ℂ} (hS : IsCompact S) (hSK : S⊆(realCarrier K)ᶜ)
    {mu : ℂ→Measure K} {nu : Measure K}
    (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p)) (hnu : IsHarmonicMeasureAtInfinity K nu) :
    ∃C : ℝ,1≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu ∧ nu≤ENNReal.ofReal C•mu p := by
  letI : nu.Regular := hnu.2.1
  obtain ⟨C,hC,hbound⟩ := exists_compact_infinity_harnack_on_unit_carrier hK hK01 hS hSK
  have hC0 : 0≤C := zero_le_one.trans hC
  refine ⟨C,hC,?_⟩
  intro p hp
  letI : (mu p).Regular := (hmu p).2.1
  constructor
  · apply compact_measure_le_smul_of_continuous_integral_le hC0
    intro f hf
    obtain ⟨W,hW⟩ := hpositive f hf
    rw [(hmu p).2.2 f W,hnu.2.2 f W]
    exact (hbound W.extension W.value W.harmonic hW W.limit p hp).1
  · apply compact_measure_le_smul_of_continuous_integral_le hC0
    intro f hf
    obtain ⟨W,hW⟩ := hpositive f hf
    rw [(hmu p).2.2 f W,hnu.2.2 f W]
    exact (hbound W.extension W.value W.harmonic hW W.limit p hp).2

#print axioms harmonic_measures_compact_infinity_comparable

end Cantor.InverseSpectral.DirectCauchy
