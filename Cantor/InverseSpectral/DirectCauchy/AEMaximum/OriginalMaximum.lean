module

public import Cantor.InverseSpectral.DirectCauchy.AEMaximum.ActualMeasureMaximum

/-! # The original homogeneous carrier's almost-everywhere maximum principle

Every Green, Dirichlet, indicator-extension and measure-comparison input
is constructed from the original spectral set. This applies to every
actual harmonic measure at infinity and an arbitrary bounded-above
subharmonic function with full upper carrier traces outside a null set.
No additional behavior at infinity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_bounded_subharmonic_ae_maximum {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E))
    (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {N : Set ℝ} (hnull : (nu.map Subtype.val) N=0)
    {u : ℂ→ℝ} {M : ℝ}
    (hu : SubharmonicOn u (realCarrier (compactSpectrum E))ᶜ)
    (hub : ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤M)
    (hgood : ∀x∈compactSpectrum E,x∉N → ∀e : ℝ,0<e →
      ∀ᶠz in 𝓝[(realCarrier (compactSpectrum E))ᶜ] (x:ℂ),u z≤e) :
    ∀p∈(realCarrier (compactSpectrum E))ᶜ,u p≤0 := by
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
  obtain ⟨nu0,mu,hnu0,hmu,hcompact,hext⟩ :=
    exists_actual_homogeneous_L1_harmonic_extension hE hmin hU hk hden
  letI : IsProbabilityMeasure nu0 := hnu0.1
  have hharmonic (O : Set ℝ) (hO : IsOpen O) :
      HarmonicOnNhd (fun p : ℂ => ((mu p).map Subtype.val).real O)
        (realCarrier (compactSpectrum E))ᶜ := by
    let f : compactSpectrum E→ℝ := (Subtype.val ⁻¹' O).indicator (fun _ => (1:ℝ))
    have hfi : Integrable f nu0 :=
      (integrable_const (1:ℝ)).indicator (measurable_subtypeVal hO.measurableSet)
    have hh := (hext f hfi).1
    have heq : boundaryHarmonicIntegral mu f=
        (fun p : ℂ => ((mu p).map Subtype.val).real O) := by
      funext p
      exact indicator_boundaryHarmonicIntegral_eq_measure mu hmu hO.measurableSet p
    rw [heq] at hh
    exact hh
  exact bounded_subharmonic_le_zero_of_actual_harmonic_measure
    (isClosed_compactSpectrum hE hmin) (compactSpectrum_subset_unit_interval hmin)
    (actual_original_positive_dirichlet_solutions hE hmin hU hk hden)
    mu hmu nu hnu hharmonic
    (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (originalKelvinGreen_nonneg enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (originalKelvinGreen_tendsto_atTop enum D labels ha hb hE hmin hU hkap hkap1 hd)
    hu hub hnull hgood

#print axioms actual_original_bounded_subharmonic_ae_maximum

end Cantor.InverseSpectral.DirectCauchy
