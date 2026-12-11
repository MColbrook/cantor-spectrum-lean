module

public import Cantor.InverseSpectral.DirectCauchy.SmallPowerBoundaryData
public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicDensity

/-! # Actual L1 traces have a common positive power in harmonic-measure L2

The literal carrier measure is the previously constructed harmonic
measure. Its actual Lebesgue Lp density is proved from the original
homogeneous-set hypotheses. Indicator extension and the genuine map
change-of-measure theorem transfer the Holder estimate to the carrier
subtype. The positive exponent works for every actual L1 trace.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary

theorem exists_small_power_carrier_memLp_two {K : Set ℝ} (hK : MeasurableSet K)
    (mu : Measure K) {w : ℝ→ℝ} (hwm : Measurable w) (hw0 : ∀x,0≤w x)
    {p : ℝ} (hp : 1<p) (hw : MemLp w (ENNReal.ofReal p))
    (hrepr : volume.withDensity (fun x => ENNReal.ofReal (w x))=mu.map Subtype.val) :
    ∃beta : ℝ,0<beta ∧ ∀f : ℝ→ℂ,IntegrableOn f K →
      MemLp (fun x : K => ‖f x.val‖^beta) 2 mu := by
  obtain ⟨beta,hbeta,hpow⟩ := exists_small_power_memLp_two_withDensity hwm hw0 hp hw
  refine ⟨beta,hbeta,?_⟩
  intro f hf
  have hfi : Integrable (K.indicator f) := (integrable_indicator_iff hK).mpr hf
  have hpower := hpow (K.indicator f) hfi
  rw [hrepr] at hpower
  have hcomp := hpower.comp_of_map measurable_subtypeVal.aemeasurable
  convert! hcomp using 1
  ext x
  simp only [Function.comp_apply,indicator_of_mem x.property]

theorem actual_original_harmonic_small_power_data {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    ∃beta : ℝ,0<beta ∧ ∀f : ℝ→ℂ,IntegrableOn f (compactSpectrum E) →
      MemLp (fun x : compactSpectrum E => ‖f x.val‖^beta) 2 mu := by
  obtain ⟨hac,w,p,A,hA,hwm,hwi,hw0,hwK,hrepr,hA1,hp,hwp⟩ :=
    actual_original_harmonic_measure_density hE hmin hU hk hden mu hmu
  exact exists_small_power_carrier_memLp_two (isClosed_compactSpectrum hE hmin).measurableSet
    mu hwm hw0 hp hwp hrepr

#print axioms exists_small_power_carrier_memLp_two
#print axioms actual_original_harmonic_small_power_data

end Cantor.InverseSpectral.DirectCauchy
