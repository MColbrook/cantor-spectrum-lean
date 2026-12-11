module

public import Cantor.InverseSpectral.DirectCauchy.PoweredVitaliMajorant

/-! # Constructed actual boundary majorants for the Smirnov argument

Only original homogeneous spectral-set hypotheses and actual L1 traces
are inputs. Actual harmonic-measure density and Holder produce carrier
L2 control; genuine Vitali--Caratheodory produces a lower-semicontinuous
extended-valued majorant with actual ambient Lp control. The positive
power is chosen below the supplied actual majorant exponent and below
one. All exceptional infinity sets are explicitly null.

This prepares boundary data; it does not yet assert interior domination
or the direct Cauchy theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open scoped ENNReal

theorem exists_actual_vitali_boundary_data {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {alpha : ℝ} (halpha : 0<alpha) {plus minus : ℝ→ℂ}
    (hp : IntegrableOn plus (compactSpectrum E)) (hm : IntegrableOn minus (compactSpectrum E)) :
    ∃beta : ℝ,0<beta ∧ beta<alpha ∧ beta<1 ∧ ∃Psi : ℝ→ℝ≥0∞,
      LowerSemicontinuous Psi ∧ LowerSemicontinuous (fun t => Psi t^beta) ∧
      (∀ᵐt∂(volume:Measure ℝ),Psi t<∞) ∧
      (∀ᵐx∂nu,Psi x.val<∞) ∧ (∀ᵐx∂nu,Psi x.val^beta<∞) ∧
      MemLp (fun x : compactSpectrum E => (Psi x.val^beta).toReal) 2 nu ∧
      MemLp (fun t : ℝ => (Psi t^beta).toReal) (ENNReal.ofReal beta⁻¹) volume ∧
      ∀t∈compactSpectrum E,Psi t≠∞ →
        ‖plus t‖^beta≤(Psi t^beta).toReal ∧ ‖minus t‖^beta≤(Psi t^beta).toReal := by
  letI : IsProbabilityMeasure nu := hnu.1
  have halpha0 : 0<min alpha 1 := lt_min halpha (by norm_num)
  obtain ⟨beta,hbeta,hbetalimit,hsmall⟩ :=
    actual_original_small_power_below hE hmin hU hk hden nu hnu halpha0
  have hbetaalpha : beta<alpha := hbetalimit.trans_le (min_le_left _ _)
  have hbeta1 : beta<1 := hbetalimit.trans_le (min_le_right _ _)
  obtain ⟨Psi,hPsi,hstrict,hfinite,hint,hbound⟩ :=
    exists_lowerSemicontinuous_trace_majorant (isClosed_compactSpectrum hE hmin).measurableSet hp hm
      (by norm_num : (0:ℝ)<1)
  have hAC := (actual_original_harmonic_measure_density hE hmin hU hk hden nu hnu).1
  have hfiniteNu : ∀ᵐx∂nu,Psi x.val<∞ :=
    ae_of_ae_map measurable_subtypeVal.aemeasurable (hAC.ae_le hfinite)
  have hfinitePower : ∀ᵐx∂nu,Psi x.val^beta<∞ := by
    filter_upwards [hfiniteNu] with x hx
    simpa only [ENNReal.top_rpow_of_pos hbeta] using! ENNReal.rpow_lt_rpow hx hbeta
  have htrace : IntegrableOn (fun t : ℝ => ((Psi t).toReal:ℂ)) (compactSpectrum E) :=
    hint.ofReal.restrict
  have hcarrier : MemLp (fun x : compactSpectrum E => (Psi x.val^beta).toReal) 2 nu := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.toReal_rpow] using! hsmall (fun t => ((Psi t).toReal:ℂ)) htrace
  refine ⟨beta,hbeta,hbetaalpha,hbeta1,Psi,hPsi,
    lowerSemicontinuous_ennreal_positive_power hPsi hbeta,hfinite,hfiniteNu,hfinitePower,hcarrier,
    memLp_powered_ennreal_majorant hPsi hint hbeta,?_⟩
  intro t ht htop
  have hp0 : ‖plus t‖≤(Psi t).toReal := by
    have h := ENNReal.toReal_mono htop
      ((ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg (minus t)))).trans
        (hstrict t ht).le)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using! h
  have hm0 : ‖minus t‖≤(Psi t).toReal := by
    have h := ENNReal.toReal_mono htop
      ((ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (norm_nonneg (plus t)))).trans
        (hstrict t ht).le)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using! h
  constructor
  · simpa only [ENNReal.toReal_rpow] using! Real.rpow_le_rpow (norm_nonneg _) hp0 hbeta.le
  · simpa only [ENNReal.toReal_rpow] using! Real.rpow_le_rpow (norm_nonneg _) hm0 hbeta.le

#print axioms exists_actual_vitali_boundary_data

end Cantor.InverseSpectral.DirectCauchy
