module

public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicTestDomination
public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.TestDensity

/-! # The actual original harmonic measure has a relative A1 and Lp density

Every hypothesis is an original closed homogeneous spectral-set
hypothesis. Actual harmonic measure, test domination, singular removal,
the Radon--Nikodym theorem and the proved relative Gehring gain yield
the literal measure identity and a genuine Lebesgue Lp density for
some p>1. The conclusion applies to every actual harmonic measure at
infinity, so it is independent of choices in its Riesz construction.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_harmonic_measure_density {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    mu.map Subtype.val ≪ volume ∧ ∃ (w : ℝ → ℝ) (p A : ℝ),
      0 < A ∧ Measurable w ∧ Integrable w ∧ (∀t,0 ≤ w t) ∧
      (∀t ∉ compactSpectrum E,w t=0) ∧
      volume.withDensity (fun t => ENNReal.ofReal (w t))=mu.map Subtype.val ∧
      HasRelativeA1Bound (compactSpectrum E) w A ∧ 1 < p ∧ MemLp w (ENNReal.ofReal p) := by
  letI : IsProbabilityMeasure mu := hmu.1
  let kap : ℝ := min kappa 1
  have hkap : 0 < kap := lt_min hk (by norm_num)
  have hkap1 : kap ≤ 1 := min_le_right _ _
  have hd : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kap*r) ≤ volume (E ∩ Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  have hK := isCompact_compactSpectrum hE hmin
  have hsupport : ∀ᵐx ∂mu.map Subtype.val,x∈compactSpectrum E :=
    (ae_map_iff measurable_subtypeVal.aemeasurable hK.measurableSet).mpr
      (Eventually.of_forall (fun x => x.property))
  have hdK : ∀c ∈ compactSpectrum E,∀r : ℝ,0 < r → r ≤ 1 →
      (kap^2/100)*r ≤ volume.real (compactSpectrum E ∩ ball c r) := by
    intro c hc r hr hr1
    have ht := compactSpectrum_density hE hmin hkap hkap1 hd hc hr hr1
    have ht' := ENNReal.toReal_mono
      (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne) ht
    rw [ENNReal.toReal_ofReal (by positivity)] at ht'
    simpa only [Real.ball_eq_Ioo,Measure.real] using! ht'
  obtain ⟨C,hC,htest⟩ := actual_original_harmonic_test_domination hE hmin hU hk hden mu hmu
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hkap' : 0 < kap^2/100 := by positivity
  obtain ⟨hac,w,p,hwm,hwi,hw0,hwK,hrepr,hA1,hp,hwp⟩ :=
    exists_density_memLp_of_ball_test_domination hK (mu.map Subtype.val) hsupport hCpos hkap' hdK htest
  exact ⟨hac,w,p,C/(kap^2/100),div_pos hCpos hkap',hwm,hwi,hw0,hwK,hrepr,hA1,hp,hwp⟩

theorem exists_actual_original_harmonic_density {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r))) :
    ∃mu : Measure (compactSpectrum E), IsHarmonicMeasureAtInfinity (compactSpectrum E) mu ∧
      mu.map Subtype.val ≪ volume ∧ ∃ (w : ℝ → ℝ) (p A : ℝ),
        0 < A ∧ Measurable w ∧ Integrable w ∧ (∀t,0 ≤ w t) ∧
        (∀t ∉ compactSpectrum E,w t=0) ∧
        volume.withDensity (fun t => ENNReal.ofReal (w t))=mu.map Subtype.val ∧
        HasRelativeA1Bound (compactSpectrum E) w A ∧ 1 < p ∧ MemLp w (ENNReal.ofReal p) := by
  obtain ⟨mu,hmu⟩ := exists_actual_homogeneous_harmonic_measure hE hmin hU hk hden
  exact ⟨mu,hmu,actual_original_harmonic_measure_density hE hmin hU hk hden mu hmu⟩

#print axioms actual_original_harmonic_measure_density
#print axioms exists_actual_original_harmonic_density

end Cantor.InverseSpectral.DirectCauchy
