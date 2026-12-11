module

public import Cantor.InverseSpectral.DirectCauchy.Smirnov.ActualMajorization
public import Cantor.InverseSpectral.DirectCauchy.ActualVitaliBoundaryData

/-! # A genuine Smirnov exponent below a prescribed positive threshold

This repeats the checked actual construction while retaining the exponent
upper bound. Vitali--Caratheodory is called with min(original alpha,delta),
so the same actual power majorant still applies and beta is below delta.
This allows the ambient exponent beta-inverse to be matched to the actual
reverse Holder exponent chosen later. The frozen original five sources
are unchanged; no compatibility premise is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem exists_actual_original_smirnov_majorant_below {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hunbounded : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (nu : Measure (compactSpectrum E))
    (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {F : ℂ→ℂ} (hF : NontangentialDenjoyHardyDifferential (compactSpectrum E) F)
    {delta : ℝ} (hdelta : 0<delta) :
    ∃beta : ℝ,0<beta ∧ beta<delta ∧ beta<1 ∧ ∃Phi : ℝ→ℝ≥0∞,
      LowerSemicontinuous Phi ∧
      (∀ᵐt∂(volume:Measure ℝ),Phi t<∞) ∧ (∀ᵐx∂nu,Phi x.val<∞) ∧
      MemLp (fun x : compactSpectrum E => (Phi x.val).toReal) 2 nu ∧
      MemLp (fun t : ℝ => (Phi t).toReal) (ENNReal.ofReal beta⁻¹) volume ∧
      HarmonicOnNhd (boundaryHarmonicIntegral mu
        (fun x : compactSpectrum E => (Phi x.val).toReal)) (realCarrier (compactSpectrum E))ᶜ ∧
      (∀p∈(realCarrier (compactSpectrum E))ᶜ,
        0≤boundaryHarmonicIntegral mu (fun x : compactSpectrum E => (Phi x.val).toReal) p) ∧
      ∀p∈(realCarrier (compactSpectrum E))ᶜ,
        ‖F p‖^beta≤boundaryHarmonicIntegral mu (fun x : compactSpectrum E => (Phi x.val).toReal) p := by
  letI : IsProbabilityMeasure nu := hnu.1
  obtain ⟨alpha,halpha,U,hUh,hU0,hmajorant⟩ := hF.powerMajorant
  obtain ⟨plus,minus,hpi,hmi,hplus,hminus⟩ := hF.integrableTraces
  have halphaDelta : 0<min alpha delta := lt_min halpha hdelta
  obtain ⟨beta,hbeta,hbaDelta,hb1,Psi,hPsi,hPsiPower,hfiniteVol,hfiniteNu,hfinitePower,hcarrier,hambient,hbound⟩ :=
    exists_actual_vitali_boundary_data hE hmin hunbounded hk hden nu hnu halphaDelta hpi hmi
  have hba : beta<alpha := hbaDelta.trans_le (min_le_left _ _)
  have hbd : beta<delta := hbaDelta.trans_le (min_le_right _ _)
  let Phi : ℝ→ℝ≥0∞ := fun t => Psi t^beta
  have hfinitePhiVol : ∀ᵐt∂(volume:Measure ℝ),Phi t<∞ := by
    filter_upwards [hfiniteVol] with t ht
    simpa only [Phi,ENNReal.top_rpow_of_pos hbeta] using! ENNReal.rpow_lt_rpow ht hbeta
  have hfinitePhiK : ∀ᵐt∂volume.restrict (compactSpectrum E),Phi t<∞ :=
    ae_restrict_of_ae hfinitePhiVol
  have hint : Integrable (fun x : compactSpectrum E => (Phi x.val).toReal) nu :=
    hcarrier.integrable (by norm_num)
  have hbounds : ∀ᵐt∂volume.restrict (compactSpectrum E),
      ‖plus t‖^beta≤(Phi t).toReal ∧ ‖minus t‖^beta≤(Phi t).toReal := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (isClosed_compactSpectrum hE hmin).measurableSet,
      ae_restrict_of_ae hfiniteVol] with t htK ht
    exact hbound t htK ht.ne
  obtain ⟨hHh,hHi,hH0⟩ := actual_original_boundary_harmonic_integral
    hE hmin hunbounded hk hden mu hmu nu hnu hint
  refine ⟨beta,hbeta,hbd,hb1,Phi,hPsiPower,hfinitePhiVol,hfinitePower,hcarrier,hambient,hHh,
    hH0 (Eventually.of_forall (fun x => ENNReal.toReal_nonneg)),?_⟩
  exact actual_original_smirnov_majorization_with_data hE hmin hunbounded hk hden
    mu hmu nu hnu hF.holomorphic hbeta hba hUh hU0 hmajorant hplus hminus
    hPsiPower hfinitePower hint hfinitePhiK hbounds

#print axioms exists_actual_original_smirnov_majorant_below

end Cantor.InverseSpectral.DirectCauchy
