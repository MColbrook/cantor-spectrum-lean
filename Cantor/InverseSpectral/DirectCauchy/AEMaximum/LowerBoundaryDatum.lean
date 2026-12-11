module

public import Cantor.InverseSpectral.DirectCauchy.AEMaximum.ActualMeasureMaximum
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Full lower boundary traces for actual lower semicontinuous data

An extended nonnegative datum may be infinite on a null set. Its
toReal is integrated only after that set is discarded by actual
point/infinity absolute continuity. Relatively open superlevel sets
and the proved open-indicator boundary limit give full lower traces
at every point where the datum is finite.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem actual_harmonic_integral_lower_boundary_ennreal
    {K : Set ℝ}
    (hpositive : ∀f : C(K,ℝ), (∀x,0≤f x) →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    (mu : ℂ→Measure K) (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p))
    (nu : Measure K) {Phi : K→ℝ≥0∞} (hPhi : LowerSemicontinuous Phi)
    (hfinite : ∀ᵐx∂nu,Phi x<∞)
    (hac : ∀p∈(realCarrier K)ᶜ,mu p≪nu)
    (hi : ∀p∈(realCarrier K)ᶜ,Integrable (fun x => (Phi x).toReal) (mu p))
    (c : K) (hc : Phi c≠∞) {a : ℝ} (ha : a<(Phi c).toReal) :
    ∀ᶠp in 𝓝[(realCarrier K)ᶜ] (c.val:ℂ),
      a≤boundaryHarmonicIntegral mu (fun x => (Phi x).toReal) p := by
  by_cases ha0 : a<0
  · apply Eventually.of_forall
    intro p
    change a≤∫x,(Phi x).toReal∂mu p
    exact ha0.le.trans (integral_nonneg (fun x => ENNReal.toReal_nonneg))
  have ha0' : 0≤a := le_of_not_gt ha0
  obtain ⟨b,hab,hb⟩ := exists_between ha
  have hb0 : 0≤b := ha0'.trans hab.le
  let V : Set K := Phi ⁻¹' Ioi (ENNReal.ofReal b)
  have hV : IsOpen V := hPhi.isOpen_preimage _
  obtain ⟨O,hO,hOV⟩ := (Topology.IsInducing.subtypeVal.isOpen_iff).mp hV
  have hcV : c∈V := (ENNReal.ofReal_lt_iff_lt_toReal hb0 hc).mpr hb
  have hcO : c.val∈O := by rw [←hOV] at hcV;exact hcV
  have htrace := (actual_harmonic_measure_open_boundary_one hpositive mu hmu hO c.property hcO).const_mul b
  rw [mul_one] at htrace
  have hbound : ∀p∈(realCarrier K)ᶜ,
      b*((mu p).map Subtype.val).real O≤boundaryHarmonicIntegral mu (fun x => (Phi x).toReal) p := by
    intro p hp
    letI : IsProbabilityMeasure (mu p) := (hmu p).1
    have hfi : Integrable ((Subtype.val ⁻¹' O).indicator (fun _ : K => b)) (mu p) :=
      (integrable_const b).indicator (measurable_subtypeVal hO.measurableSet)
    have hle : ∀ᵐx∂mu p,(Subtype.val ⁻¹' O).indicator (fun _ : K => b) x≤(Phi x).toReal := by
      filter_upwards [(hac p hp).ae_le hfinite] with x hx
      by_cases hxO : x.val∈O
      · rw [indicator_of_mem (show x∈Subtype.val ⁻¹' O from hxO)]
        have hxV : x∈V := by rw [←hOV];exact hxO
        exact ((ENNReal.ofReal_lt_iff_lt_toReal hb0 hx.ne).mp hxV).le
      · rw [indicator_of_notMem (show x∉Subtype.val ⁻¹' O from hxO)]
        exact ENNReal.toReal_nonneg
    have hmono := integral_mono_ae hfi (hi p hp) hle
    have heq : (∫x,(Subtype.val ⁻¹' O).indicator (fun _ : K => b) x∂mu p)=
        b*((mu p).map Subtype.val).real O := by
      rw [integral_indicator (measurable_subtypeVal hO.measurableSet)]
      simp only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
        Measure.map_apply measurable_subtypeVal hO.measurableSet]
      ring
    change b*((mu p).map Subtype.val).real O≤∫x,(Phi x).toReal∂mu p
    rw [←heq]
    exact hmono
  have hevent : ∀ᶠp in 𝓝[(realCarrier K)ᶜ] (c.val:ℂ),
      a<b*((mu p).map Subtype.val).real O :=
    (htrace.eventually (lt_mem_nhds hab)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hevent,self_mem_nhdsWithin] with p hp hpK
  exact hp.le.trans (hbound p hpK)

theorem actual_original_harmonic_integral_lower_boundary_ennreal {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (nu : Measure (compactSpectrum E))
    (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {Phi : compactSpectrum E→ℝ≥0∞} (hPhi : LowerSemicontinuous Phi)
    (hfinite : ∀ᵐx∂nu,Phi x<∞) (hi : Integrable (fun x => (Phi x).toReal) nu)
    (c : compactSpectrum E) (hc : Phi c≠∞) {a : ℝ} (ha : a<(Phi c).toReal) :
    ∀ᶠp in 𝓝[(realCarrier (compactSpectrum E))ᶜ] (c.val:ℂ),
      a≤boundaryHarmonicIntegral mu (fun x => (Phi x).toReal) p := by
  letI : CompactSpace (compactSpectrum E) :=
    isCompact_iff_compactSpace.mp (isCompact_compactSpectrum hE hmin)
  have hpositive := actual_original_positive_dirichlet_solutions hE hmin hU hk hden
  have hcomp (p : ℂ) (hp : p∈(realCarrier (compactSpectrum E))ᶜ) :=
    harmonic_measures_point_infinity_comparable (isClosed_compactSpectrum hE hmin)
      (compactSpectrum_subset_unit_interval hmin) hpositive hp (hmu p) hnu
  have hac : ∀p∈(realCarrier (compactSpectrum E))ᶜ,mu p≪nu := by
    intro p hp
    obtain ⟨C,hC,hl,hr,hac,hrac⟩ := hcomp p hp
    exact hac
  have hip : ∀p∈(realCarrier (compactSpectrum E))ᶜ,
      Integrable (fun x => (Phi x).toReal) (mu p) := by
    intro p hp
    obtain ⟨C,hC,hl,hr,hac,hrac⟩ := hcomp p hp
    exact hi.of_measure_le_smul ENNReal.ofReal_ne_top hl
  exact actual_harmonic_integral_lower_boundary_ennreal hpositive mu hmu nu hPhi hfinite hac hip c hc ha

#print axioms actual_harmonic_integral_lower_boundary_ennreal
#print axioms actual_original_harmonic_integral_lower_boundary_ennreal

end Cantor.InverseSpectral.DirectCauchy
