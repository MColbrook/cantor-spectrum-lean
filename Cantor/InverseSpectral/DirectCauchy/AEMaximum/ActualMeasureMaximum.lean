module

public import Cantor.InverseSpectral.DirectCauchy.AEMaximum.NullBoundaryMaximum
public import Cantor.InverseSpectral.DirectCauchy.OriginalIndicatorBoundary
public import Cantor.InverseSpectral.DirectCauchy.HomogeneousMeasurableExtension
public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenPositive

/-! # The null-boundary maximum principle for actual harmonic measures

The functions controlling open exceptional sets are the literal pushed
point harmonic-measure values. Their carrier trace is the proved full
planar open-indicator limit. Actual point/infinity comparison, without
an absolute-continuity premise, supplies the measure domination.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem bounded_subharmonic_le_zero_of_actual_harmonic_measure
    {K N : Set ℝ} [CompactSpace K] (hK : IsClosed K) (hK01 : K⊆Icc 0 1)
    (hpositive : ∀f : C(K,ℝ), (∀x,0≤f x) →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    (mu : ℂ→Measure K) (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p))
    (nu : Measure K) (hnu : IsHarmonicMeasureAtInfinity K nu)
    (hharmonic : ∀O : Set ℝ,IsOpen O →
      HarmonicOnNhd (fun p : ℂ => ((mu p).map Subtype.val).real O) (realCarrier K)ᶜ)
    {g : ℂ→ℝ} (hgc : Continuous g) (hgh : HarmonicOnNhd g (realCarrier K)ᶜ)
    (hg0 : ∀z,0≤g z) (hgGrowth : Tendsto g (cobounded ℂ) atTop)
    {u : ℂ→ℝ} {M : ℝ} (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hub : ∀z∈(realCarrier K)ᶜ,u z≤M)
    (hnull : (nu.map Subtype.val) N=0)
    (hgood : ∀x∈K,x∉N → ∀e : ℝ,0<e →
      ∀ᶠz in 𝓝[(realCarrier K)ᶜ] (x:ℂ),u z≤e) :
    ∀p∈(realCarrier K)ᶜ,u p≤0 := by
  letI : IsProbabilityMeasure nu := hnu.1
  apply bounded_subharmonic_le_zero_of_null_carrier_exception hK (nu.map Subtype.val)
    (fun O p => ((mu p).map Subtype.val).real O) hharmonic
    (fun O hO p hp => measureReal_nonneg) ?_ ?_ hgc hgh hg0 hgGrowth hu hub hnull hgood
  · intro O hO x hx hxO
    exact (actual_harmonic_measure_open_boundary_one hpositive mu hmu hO hx hxO).mono_left
      nhdsWithin_le_nhds
  · intro p hp
    obtain ⟨C,hC,hleft,-,-,-⟩ :=
      harmonic_measures_point_infinity_comparable hK hK01 hpositive hp (hmu p) hnu
    have hC0 : 0≤C := zero_le_one.trans hC
    letI : IsProbabilityMeasure (mu p) := (hmu p).1
    refine ⟨C,hC0,?_⟩
    intro O hO
    have hle := hleft (Subtype.val ⁻¹' O)
    rw [Measure.smul_apply,smul_eq_mul] at hle
    have hleR := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top nu _)) hle
    simpa only [Measure.real,Measure.map_apply measurable_subtypeVal hO.measurableSet,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hC0] using hleR

#print axioms bounded_subharmonic_le_zero_of_actual_harmonic_measure

end Cantor.InverseSpectral.DirectCauchy
