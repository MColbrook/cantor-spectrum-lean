module

public import Cantor.InverseSpectral.DirectCauchy.SmallPowerTraceMeasure

/-! # Actual smaller trace powers and compatibility with a given majorant

Finite harmonic measure permits decreasing the positive trace exponent.
Thus the constructed L2 exponent can be chosen strictly smaller than
any actual power-majorant exponent. No trace measurability is inferred
backwards from a power: the proof composes the already measurable
powered function with another genuine real power.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open scoped ENNReal

theorem memLp_two_norm_power_of_le_one {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {nu : Measure X} [IsFiniteMeasure nu]
    {f : X→F} (hf : MemLp f 2 nu) {gamma : ℝ} (hg : 0<gamma) (hg1 : gamma≤1) :
    MemLp (fun x => ‖f x‖^gamma) 2 nu := by
  have hmeas : AEStronglyMeasurable (fun x => ‖f x‖^gamma) nu :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const gamma).aestronglyMeasurable
  have hint2 : Integrable (fun x => ‖f x‖^(2:ℝ)) nu := by
    simpa only [ENNReal.toReal_ofNat] using!
      hf.integrable_norm_rpow (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠∞)
  have hint := integrable_norm_rpow_of_le hf.aestronglyMeasurable
    (show 0≤2*gamma by positivity) (show (0:ℝ)≤2 by norm_num) (by linarith : 2*gamma≤2) hint2
  apply (integrable_norm_rpow_iff hmeas (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠∞)).mp
  convert! hint using 1
  ext x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simp only [ENNReal.toReal_ofNat]
  rw [←Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

theorem memLp_two_trace_power_mono {X : Type*} [MeasurableSpace X]
    {nu : Measure X} [IsFiniteMeasure nu] {f : X→ℂ} {beta beta0 : ℝ}
    (hbeta : 0<beta) (hbeta0 : 0<beta0) (hbetaLe : beta≤beta0)
    (hf : MemLp (fun x => ‖f x‖^beta0) 2 nu) : MemLp (fun x => ‖f x‖^beta) 2 nu := by
  let gamma : ℝ := beta/beta0
  have hg : 0<gamma := div_pos hbeta hbeta0
  have hg1 : gamma≤1 := (div_le_one hbeta0).mpr hbetaLe
  have hscaled := memLp_two_norm_power_of_le_one hf hg hg1
  convert! hscaled using 1
  ext x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ←Real.rpow_mul (norm_nonneg _)]
  congr 1
  dsimp only [gamma]
  field_simp [hbeta0.ne']

theorem actual_original_small_power_below {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {alpha : ℝ} (halpha : 0<alpha) :
    ∃beta : ℝ,0<beta ∧ beta<alpha ∧ ∀f : ℝ→ℂ,IntegrableOn f (compactSpectrum E) →
      MemLp (fun x : compactSpectrum E => ‖f x.val‖^beta) 2 nu := by
  letI : IsProbabilityMeasure nu := hnu.1
  obtain ⟨beta0,hbeta0,hpower⟩ := actual_original_harmonic_small_power_data hE hmin hU hk hden nu hnu
  let beta : ℝ := min beta0 (alpha/2)
  have hbeta : 0<beta := lt_min hbeta0 (half_pos halpha)
  refine ⟨beta,hbeta,?_,?_⟩
  · exact (min_le_right _ _).trans_lt (by linarith)
  · intro f hf
    exact memLp_two_trace_power_mono hbeta hbeta0 (min_le_left _ _) (hpower f hf)

#print axioms memLp_two_norm_power_of_le_one
#print axioms memLp_two_trace_power_mono
#print axioms actual_original_small_power_below

end Cantor.InverseSpectral.DirectCauchy
