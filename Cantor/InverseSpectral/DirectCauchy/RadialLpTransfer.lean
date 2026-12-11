module

public import Cantor.InverseSpectral.DirectCauchy.RadialDistribution
public import Cantor.InverseSpectral.DirectCauchy.DistributionMoments

/-! # The genuine all-positive-exponent harmonic maximal transfer

This proves the local real-line estimate of Zinsmeister's Proposition 5
for the actual radial and cone suprema. All geometric, Harnack, Vitali and
layer-cake arguments occur in the proved dependencies. The harmless
normalizing constant C is uniform in the carrier and harmonic function.
This theorem does not assert the separate construction of a harmonic
majorant or the direct Cauchy theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_radial_Lp_transfer :
    ∃C : ℝ,1≤C ∧ ∀(K : Set ℝ),IsClosed K → K⊆Icc (0:ℝ) 1 → 0∈K →
      ∀kappa : ℝ,0<kappa →
      (∀t∈K,∀r : ℝ,0<r → r≤1 →
        ENNReal.ofReal (kappa*r)≤volume (K∩Ioo (t-r) (t+r))) → ∀u : ℂ→ℝ,
      HarmonicOnNhd u (realCarrier K)ᶜ → (∀z∈(realCarrier K)ᶜ,0≤u z) →
      ∀p : ℝ,0<p →
        ENNReal.ofReal (kappa/8)*(∫⁻x in Icc (-1:ℝ) 2,
          (radialMaximal u x/ENNReal.ofReal C)^p)≤
          4*(∫⁻t in K,(coneMaximal u t)^p) := by
  obtain ⟨C,hC,hdistribution⟩ := exists_radial_distribution_transfer
  refine ⟨C,hC,?_⟩
  intro K hK hK01 h0 kappa hk hden u hu hn p hp
  have hCpos : 0<C := lt_of_lt_of_le zero_lt_one hC
  have hC0 : ENNReal.ofReal C≠0 := (ENNReal.ofReal_pos.mpr hCpos).ne'
  have hCtop : ENNReal.ofReal C≠∞ := ENNReal.ofReal_ne_top
  have hupper : HarmonicOnNhd u UpperHalfPlane.upperHalfPlaneSet := by
    apply hu.mono
    intro z hz hcarrier
    exact hz.ne' hcarrier.1
  have hR : Measurable (radialMaximal u) :=
    measurable_radialMaximal hupper.continuousOn
  have hF : Measurable (fun x => radialMaximal u x/ENNReal.ofReal C) :=
    hR.div_const _
  apply moment_comparison_of_distribution (volume.restrict (Icc (-1:ℝ) 2))
    (volume.restrict K) hF (measurable_coneMaximal u) ENNReal.ofReal_ne_top (by norm_num) _ hp
  intro lambda
  have hset : {x|lambda<radialMaximal u x/ENNReal.ofReal C}=
      {x|ENNReal.ofReal C*lambda<radialMaximal u x} := by
    ext x
    change (lambda<radialMaximal u x/ENNReal.ofReal C)↔
      ENNReal.ofReal C*lambda<radialMaximal u x
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl hCtop),mul_comm]
  rw [hset,Measure.restrict_apply (measurableSet_lt measurable_const hR),
    Measure.restrict_apply (measurableSet_lt measurable_const (measurable_coneMaximal u))]
  simpa only [inter_comm] using hdistribution K hK hK01 h0 kappa hk hden u hu hn lambda

theorem actual_compactified_radial_Lp_transfer {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    ∃C : ℝ,1≤C ∧ ∀u : ℂ→ℝ,
      HarmonicOnNhd u (realCarrier (compactSpectrum E))ᶜ →
      (∀z∈(realCarrier (compactSpectrum E))ᶜ,0≤u z) → ∀p : ℝ,0<p →
        ENNReal.ofReal (kappa^2/800)*(∫⁻x in Icc (-1:ℝ) 2,
          (radialMaximal u x/ENNReal.ofReal C)^p)≤
          4*(∫⁻t in compactSpectrum E,(coneMaximal u t)^p) := by
  obtain ⟨C,hC,htransfer⟩ := exists_radial_Lp_transfer
  refine ⟨C,hC,?_⟩
  intro u hu hn p hp
  have h := htransfer (compactSpectrum E) (isClosed_compactSpectrum hE hmin)
    (compactSpectrum_subset_unit_interval hmin) (compactSpectrum_endpoints hmin).1
    (kappa^2/100) (by positivity)
    (fun t ht r hr hr1 => compactSpectrum_density hE hmin hk hk1 hden ht hr hr1) u hu hn p hp
  have hcoef : (kappa^2/100)/8=kappa^2/800 := by ring
  simpa only [hcoef] using h

#print axioms exists_radial_Lp_transfer
#print axioms actual_compactified_radial_Lp_transfer

end Cantor.InverseSpectral.DirectCauchy
