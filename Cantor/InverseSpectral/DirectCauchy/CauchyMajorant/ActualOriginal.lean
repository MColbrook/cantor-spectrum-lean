module

public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.WholeDomain
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.OriginalDensity
public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.CarrierMoment
public import Cantor.InverseSpectral.DirectCauchy.HomogeneousMeasurableExtension
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureReflection

/-! # Original hypotheses construct a whole-domain power majorant for every finite Cauchy measure

The measure may be singular. The actual original harmonic measures,
their Lp density, the actual weighted finite-height cone datum, local
Poisson mass and real-gap Harnack construct a nonnegative harmonic
majorant on the entire carrier complement. No cone-integrability,
density, absolute-continuity or harmonic-majorant input is assumed for
the Cauchy measure.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem actual_original_finite_measure_cauchy_power_majorant {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (rho : Measure ℝ) [IsFiniteMeasure rho]
    (hrho : rho (compactSpectrum E)ᶜ=0) :
    HasPowerHarmonicMajorant (compactSpectrum E) (resolventTransform rho) := by
  obtain ⟨nu,mu,hnu,hmu,hcomp,hext⟩ :=
    exists_actual_homogeneous_L1_harmonic_extension hE hmin hU hk hden
  letI : IsProbabilityMeasure nu := hnu.1
  obtain ⟨hacVol,w,p,A,hA,hwm,hwi,hw0,hwK,hrepr,hA1,hp,hwp⟩ :=
    actual_original_harmonic_measure_density hE hmin hU hk hden nu hnu
  have hK := isCompact_compactSpectrum hE hmin
  have hK01 := compactSpectrum_subset_unit_interval hmin
  obtain ⟨beta,g,hbeta,hbeta1,hg0,hgi,hcone⟩ :=
    exists_actual_finite_cauchy_cone_datum hK.measurableSet hK01 nu hwm hp hwp hrepr rho
  have hH := (hext g hgi).1
  have hgiPoint := (hext g hgi).2.1
  have hac (z : ℂ) (hz : z∈(realCarrier (compactSpectrum E))ᶜ) : mu z≪nu := by
    obtain ⟨C,hC,hbound⟩ := hcomp {z} isCompact_singleton
      (by intro t ht;simpa only [mem_singleton_iff.mp ht] using! hz)
    exact Measure.absolutelyContinuous_of_le_smul (hbound z (mem_singleton _)).1
  have hpositive (f : C(compactSpectrum E,ℝ)) (hf : ∀t,0≤f t) :
      ∃W : BoundedDirichletInfinityWitness (compactSpectrum E) f,∀z,0≤W.extension z :=
    actual_original_positive_dirichlet_solutions hE hmin hU hk hden f hf
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  have heta : 0<kap^2/200 := by positivity
  have hvol := compactSpectrum_density_real_upto_two hE hmin hkap (min_le_right _ _) hd
  have hrhoAE : ∀ᵐt∂rho,t∈compactSpectrum E := ae_iff.mpr hrho
  obtain ⟨D,hD,hupper⟩ := upper_compact_cauchy_power_le_boundary_integral hK
    (compactSpectrum_endpoints hmin).1 hpositive heta hvol rho hrhoAE mu nu hmu hac
    hg0 hgiPoint hH hbeta hcone
  have hH0 (z : ℂ) (hz : z∈(realCarrier (compactSpectrum E))ᶜ) :
      0≤boundaryHarmonicIntegral mu g z := integral_nonneg hg0
  obtain ⟨V,hV,hV0,hmajorant⟩ := whole_domain_cauchy_power_majorant_of_upper_control hK01
    rho hrhoAE hbeta hH hH0
    (fun z => actual_original_boundary_harmonic_integral_reflection hE hmin hU hk hden mu hmu g z)
    hD hupper
  exact ⟨beta,hbeta,V,hV,hV0,hmajorant⟩

#print axioms actual_original_finite_measure_cauchy_power_majorant

end Cantor.InverseSpectral.DirectCauchy
