module

public import Cantor.InverseSpectral.DirectCauchy.OriginalLscConeMoment
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.PrescribedExponent
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureReflection
public import Cantor.InverseSpectral.DirectCauchy.SymmetricMajorantCauchy

/-! # The genuine non-tangential Direct Cauchy theorem for the original carrier

Only the original closed homogeneous half-line set assumptions and the
literal non-tangential Hardy differential conditions are inputs. Actual
harmonic measures are constructed. The reverse Holder threshold selects
a compatible strictly smaller power. The actual Smirnov majorant and
proved cone moment give both radial Hardy endpoints and the Cauchy jump
identity on the entire carrier complement. No Hardy, density, majorant,
maximal, Cauchy or Abel-injectivity conclusion is assumed as an oracle.

This assembles the checked project proofs following Zinsmeister (1989),
Corollary 1(6), with explicit attribution in the supporting sources.
It does not assert membership of a constructed divisor differential.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal ComplexConjugate

theorem actual_original_nontangential_cauchy_formula {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {F : ℂ→ℂ} (hF : NontangentialDenjoyHardyDifferential (compactSpectrum E) F)
    {plus minus : ℝ→ℂ} (hpi : IntegrableOn plus (compactSpectrum E))
    (hmi : IntegrableOn minus (compactSpectrum E))
    (hp : ∀ᵐ(t : ℝ) ∂volume.restrict (compactSpectrum E),HasUpperNontangentialTrace F t (plus t))
    (hm : ∀ᵐ(t : ℝ) ∂volume.restrict (compactSpectrum E),HasLowerNontangentialTrace F t (minus t)) :
    EqOn F (boundaryCauchyIntegral (compactSpectrum E) plus minus) (realCarrier (compactSpectrum E))ᶜ := by
  obtain ⟨nu,mu,hnu,hmu,hpoint⟩ := exists_actual_homogeneous_harmonic_kernel hE hmin hU hk hden
  letI : IsProbabilityMeasure nu := hnu.1
  obtain ⟨q,hq,hqbound⟩ := actual_original_lsc_cone_moment_finite hE hmin hU hk hden nu hnu mu hmu
  have hq0 : 0<q := zero_lt_one.trans hq
  obtain ⟨beta,hbeta,hbq,hb1,Phi,hPhi,hfiniteVol,hfiniteNu,hPhiL2,hPhiLp,hH,hH0,hmajorant⟩ :=
    exists_actual_original_smirnov_majorant_below hE hmin hU hk hden mu hmu nu hnu hF
      (inv_pos.mpr hq0)
  have hP : q<beta⁻¹ := (lt_inv_comm₀ hq0 hbeta).2 hbq
  have hPhiI : Integrable (fun x : compactSpectrum E => (Phi x.val).toReal) nu :=
    hPhiL2.integrable (by norm_num)
  have hcone := hqbound beta⁻¹ hP Phi hPhi hfiniteVol hfiniteNu hPhiI hPhiLp
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  let eta : ℝ := kap^2/100
  have heta : 0<eta := by dsimp only [eta];positivity
  have hdenK : ∀t∈compactSpectrum E,∀r : ℝ,0<r → r≤1 →
      ENNReal.ofReal (eta*r)≤volume (compactSpectrum E∩Ioo (t-r) (t+r)) := by
    intro t ht r hr hr1
    exact compactSpectrum_density hE hmin hkap hkap1 hd ht hr hr1
  exact cauchy_of_symmetric_majorant_and_cone_moment
    (isCompact_compactSpectrum hE hmin) (compactSpectrum_subset_unit_interval hmin)
    (compactSpectrum_endpoints hmin).1 heta hdenK hF.holomorphic hF.zeroAtInfinity hH hH0
    (fun p => actual_original_boundary_harmonic_integral_reflection hE hmin hU hk hden mu hmu
      (fun x : compactSpectrum E => (Phi x.val).toReal) p)
    hbeta hmajorant hcone hpi hmi hp hm

theorem actual_original_nontangential_direct_cauchy {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {F : ℂ→ℂ} (hF : NontangentialDenjoyHardyDifferential (compactSpectrum E) F) :
    ∃plus minus : ℝ→ℂ,IntegrableOn plus (compactSpectrum E) ∧
      IntegrableOn minus (compactSpectrum E) ∧
      (∀ᵐ(t : ℝ) ∂volume.restrict (compactSpectrum E),HasUpperNontangentialTrace F t (plus t)) ∧
      (∀ᵐ(t : ℝ) ∂volume.restrict (compactSpectrum E),HasLowerNontangentialTrace F t (minus t)) ∧
      EqOn F (boundaryCauchyIntegral (compactSpectrum E) plus minus) (realCarrier (compactSpectrum E))ᶜ := by
  obtain ⟨plus,minus,hpi,hmi,hp,hm⟩ := hF.integrableTraces
  exact ⟨plus,minus,hpi,hmi,hp,hm,
    actual_original_nontangential_cauchy_formula hE hmin hU hk hden hF hpi hmi hp hm⟩

theorem actual_original_nontangential_equal_traces_zero {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {F : ℂ→ℂ} (hF : NontangentialDenjoyHardyDifferential (compactSpectrum E) F)
    {plus minus : ℝ→ℂ} (hpi : IntegrableOn plus (compactSpectrum E))
    (hmi : IntegrableOn minus (compactSpectrum E))
    (hp : ∀ᵐ(t : ℝ) ∂volume.restrict (compactSpectrum E),HasUpperNontangentialTrace F t (plus t))
    (hm : ∀ᵐ(t : ℝ) ∂volume.restrict (compactSpectrum E),HasLowerNontangentialTrace F t (minus t))
    (heq : plus=ᵐ[volume.restrict (compactSpectrum E)] minus) :
    EqOn F 0 (realCarrier (compactSpectrum E))ᶜ := by
  intro z hz
  change F z=0
  rw [actual_original_nontangential_cauchy_formula hE hmin hU hk hden hF hpi hmi hp hm hz]
  exact boundaryCauchyIntegral_eq_zero_of_trace_eq heq z

#print axioms actual_original_nontangential_cauchy_formula
#print axioms actual_original_nontangential_direct_cauchy
#print axioms actual_original_nontangential_equal_traces_zero

end Cantor.InverseSpectral.DirectCauchy
