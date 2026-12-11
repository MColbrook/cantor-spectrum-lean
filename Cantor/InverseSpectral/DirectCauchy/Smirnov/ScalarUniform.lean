module

public import Cantor.InverseSpectral.DirectCauchy.Smirnov.ScalarMajorization
public import Cantor.InverseSpectral.DirectCauchy.ActualVitaliBoundaryData

/-! # One actual harmonic majorant for scalar norms with the same trace

The exponent and extended Vitali datum are chosen once from the common
integrable trace and one fixed positive power exponent. Individual
majorants of that power may have arbitrary finite constants. Scalar
Smirnov majorization removes those constants separately, yielding one
literal harmonic integral which dominates the whole family.

The boundary-data construction reuses the attributed checked
ActualMajorization proof by AI agent `/root/interval_merging`; no global
holomorphic realization of the scalar norms is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem exists_actual_uniform_scalar_smirnov_majorant {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {alpha : ℝ} (ha : 0<alpha) (u : ℕ→ℂ→ℝ) (hu0 : ∀n z,0≤u n z)
    (hpow : ∀n,∀beta : ℝ,0<beta →
      SubharmonicOn (fun z => u n z^beta) (realCarrier (compactSpectrum E))ᶜ)
    (hmajorant : ∀n,∃U : ℂ→ℝ,HarmonicOnNhd U (realCarrier (compactSpectrum E))ᶜ ∧
      (∀z∈(realCarrier (compactSpectrum E))ᶜ,0≤U z) ∧
      ∀z∈(realCarrier (compactSpectrum E))ᶜ,u n z^alpha≤U z)
    {trace : ℝ→ℝ} (htrace0 : ∀x,0≤trace x)
    (htraceI : IntegrableOn trace (compactSpectrum E))
    (hplus : ∀n,∀ᵐ(x : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun eta : ℝ => u n ((x:ℂ)+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 (trace x)))
    (hminus : ∀n,∀ᵐ(x : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun eta : ℝ => u n ((x:ℂ)-(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 (trace x))) :
    ∃beta : ℝ,0<beta ∧ beta<alpha ∧ beta<1 ∧ ∃Phi : ℝ→ℝ≥0∞,
      LowerSemicontinuous Phi ∧
      (∀ᵐt∂(volume:Measure ℝ),Phi t<∞) ∧ (∀ᵐx∂nu,Phi x.val<∞) ∧
      MemLp (fun x : compactSpectrum E => (Phi x.val).toReal) 2 nu ∧
      MemLp (fun t : ℝ => (Phi t).toReal) (ENNReal.ofReal beta⁻¹) volume ∧
      HarmonicOnNhd (boundaryHarmonicIntegral mu
        (fun x : compactSpectrum E => (Phi x.val).toReal)) (realCarrier (compactSpectrum E))ᶜ ∧
      (∀p∈(realCarrier (compactSpectrum E))ᶜ,
        0≤boundaryHarmonicIntegral mu (fun x : compactSpectrum E => (Phi x.val).toReal) p) ∧
      ∀n,∀p∈(realCarrier (compactSpectrum E))ᶜ,
        u n p^beta≤boundaryHarmonicIntegral mu (fun x : compactSpectrum E => (Phi x.val).toReal) p := by
  letI : IsProbabilityMeasure nu := hnu.1
  have htraceC : IntegrableOn (fun x => (trace x:ℂ)) (compactSpectrum E) := htraceI.ofReal
  obtain ⟨beta,hbeta,hba,hb1,Psi,hPsi,hPsiPower,hfiniteVol,hfiniteNu,hfinitePower,hcarrier,hambient,hbound⟩ :=
    exists_actual_vitali_boundary_data hE hmin hU hk hden nu hnu ha htraceC htraceC
  let Phi : ℝ→ℝ≥0∞ := fun t => Psi t^beta
  have hfinitePhiVol : ∀ᵐt∂(volume:Measure ℝ),Phi t<∞ := by
    filter_upwards [hfiniteVol] with t ht
    simpa only [Phi,ENNReal.top_rpow_of_pos hbeta] using! ENNReal.rpow_lt_rpow ht hbeta
  have hfinitePhiK : ∀ᵐt∂volume.restrict (compactSpectrum E),Phi t<∞ :=
    ae_restrict_of_ae hfinitePhiVol
  have hint : Integrable (fun x : compactSpectrum E => (Phi x.val).toReal) nu :=
    hcarrier.integrable (by norm_num)
  have hbounds : ∀ᵐt∂volume.restrict (compactSpectrum E),trace t^beta≤(Phi t).toReal := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (isClosed_compactSpectrum hE hmin).measurableSet,
      ae_restrict_of_ae hfiniteVol] with t htK ht
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (htrace0 t)] using
      (hbound t htK ht.ne).1
  obtain ⟨hHh,hHi,hH0⟩ := actual_original_boundary_harmonic_integral
    hE hmin hU hk hden mu hmu nu hnu hint
  refine ⟨beta,hbeta,hba,hb1,Phi,hPsiPower,hfinitePhiVol,hfinitePower,hcarrier,hambient,hHh,
    hH0 (Eventually.of_forall (fun x => ENNReal.toReal_nonneg)),?_⟩
  intro n
  obtain ⟨U,hUh,hU0,hUm⟩ := hmajorant n
  exact actual_original_scalar_smirnov_with_data hE hmin hU hk hden mu hmu nu hnu
    (hu0 n) hbeta hba (hpow n beta hbeta) hUh hU0 hUm htrace0 (hplus n) (hminus n)
    hPsiPower hfinitePower hint hfinitePhiK hbounds

#print axioms exists_actual_uniform_scalar_smirnov_majorant

end Cantor.InverseSpectral.DirectCauchy
