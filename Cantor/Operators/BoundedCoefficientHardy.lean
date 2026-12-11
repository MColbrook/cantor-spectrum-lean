module

public import Cantor.Operators.LocalizedHerglotz
public import Mathlib.Analysis.MeanInequalities

/-!
# Actual local Hardy moment estimates for bounded finite coefficients

The coefficients need to be bounded only on the selected measurable arc.
The input functions have actual global radial moment bounds. Mathlib's
kernel-checked finite-sum power inequality supplies the explicit constant;
no local Hardy or AC conclusion is introduced as an assumption.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set
open scoped BigOperators ENNReal

theorem finite_sum_local_rpow_bound
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] {nu : Measure X}
    {O : Set X} (hO : MeasurableSet O) {p : ℝ} (hp : 1 ≤ p)
    (F : ℕ → X → ℂ) (A G : ι → ℕ → X → ℂ)
    (M : ι → ℝ) (hM : ∀ i, 0 ≤ M i) (C : ι → ℝ≥0∞)
    (hGmeas : ∀ i n, Measurable (fun x => ENNReal.ofReal ‖G i n x‖))
    (hGbound : ∀ i n, (∫⁻ x, (ENNReal.ofReal ‖G i n x‖)^p ∂nu) ≤ C i)
    (hA : ∀ i n x, x ∈ O → ‖A i n x‖ ≤ M i)
    (hF : ∀ n x, x ∈ O → F n x=∑ i : ι, A i n x*G i n x) (n : ℕ) :
    (∫⁻ x in O, (ENNReal.ofReal ‖F n x‖)^p ∂nu) ≤
      (Fintype.card ι:ℝ≥0∞)^(p-1)*∑ i : ι, (ENNReal.ofReal (M i))^p*C i := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hpoint (x : X) (hx : x ∈ O) :
      ENNReal.ofReal ‖F n x‖ ≤
        ∑ i : ι, ENNReal.ofReal (M i)*ENNReal.ofReal ‖G i n x‖ := by
    have hreal : ‖F n x‖ ≤ ∑ i : ι, M i*‖G i n x‖ := by
      rw [hF n x hx]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA i n x hx) (norm_nonneg _)
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hM i) (norm_nonneg _))] at h
    simpa only [ENNReal.ofReal_mul (hM _)] using h
  have hK : (Fintype.card ι:ℝ≥0∞)^(p-1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by simp)
  have hpointPow (x : X) (hx : x ∈ O) :
      (ENNReal.ofReal ‖F n x‖)^p ≤ (Fintype.card ι:ℝ≥0∞)^(p-1)*
        ∑ i : ι, (ENNReal.ofReal (M i)*ENNReal.ofReal ‖G i n x‖)^p := by
    apply (ENNReal.rpow_le_rpow (hpoint x hx) hp0).trans
    simpa only [Finset.card_univ] using
      (ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
        (f := fun i : ι => ENNReal.ofReal (M i)*ENNReal.ofReal ‖G i n x‖) hp)
  calc
    _ ≤ ∫⁻ x in O, (Fintype.card ι:ℝ≥0∞)^(p-1)*
        ∑ i : ι, (ENNReal.ofReal (M i)*ENNReal.ofReal ‖G i n x‖)^p ∂nu := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hO] with x hx
      exact hpointPow x hx
    _ = (Fintype.card ι:ℝ≥0∞)^(p-1)*
        ∑ i : ι, ∫⁻ x in O, (ENNReal.ofReal (M i)*ENNReal.ofReal ‖G i n x‖)^p ∂nu := by
      rw [lintegral_const_mul' _ _ hK,lintegral_finsetSum]
      intro i _
      exact ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul (hGmeas i n))
    _ = (Fintype.card ι:ℝ≥0∞)^(p-1)*
        ∑ i : ι, (ENNReal.ofReal (M i))^p*(∫⁻ x in O, (ENNReal.ofReal ‖G i n x‖)^p ∂nu) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
    _ ≤ _ := by
      gcongr with i
      exact (setLIntegral_le_lintegral O _).trans (hGbound i n)

theorem finite_rpow_moment_constant_ne_top {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 1 ≤ p) (M : ι → ℝ) (C : ι → ℝ≥0∞) (hC : ∀ i, C i ≠ ∞) :
    (Fintype.card ι:ℝ≥0∞)^(p-1)*∑ i : ι, (ENNReal.ofReal (M i))^p*C i ≠ ∞ := by
  apply ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by simp))
  intro hsum
  obtain ⟨i,_,hi⟩ := ENNReal.sum_eq_top.mp hsum
  exact (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (le_trans zero_le_one hp) ENNReal.ofReal_ne_top) (hC i)) hi

theorem radial_norm_four_thirds_lintegral_eq {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫⁻ z : Circle, (ENNReal.ofReal ‖G ((r:ℂ)*z)‖)^(4/3:ℝ)
      ∂Cantor.InverseSpectral.Realization.normalizedCircleMeasure) =
      ENNReal.ofReal (Real.circleAverage (fun w => ‖G w‖^(4/3:ℝ)) 0 r) := by
  have hc := Cantor.InverseSpectral.Realization.continuous_radial_circle hG hr0 hr1
  have hi : Integrable (fun z : Circle => ‖G ((r:ℂ)*z)‖^(4/3:ℝ))
      Cantor.InverseSpectral.Realization.normalizedCircleMeasure :=
    (hc.norm.rpow_const (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫⁻ z : Circle, ENNReal.ofReal (‖G ((r:ℂ)*z)‖^(4/3:ℝ))
        ∂Cantor.InverseSpectral.Realization.normalizedCircleMeasure := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall fun z =>
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (G ((r:ℂ)*z)))
          (by norm_num : (0:ℝ) ≤ 4/3)
    _ = ENNReal.ofReal (∫ z : Circle, ‖G ((r:ℂ)*z)‖^(4/3:ℝ)
        ∂Cantor.InverseSpectral.Realization.normalizedCircleMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
    _ = _ := congrArg ENNReal.ofReal
      ((Cantor.InverseSpectral.Realization.integral_normalizedCircleMeasure
        (phi := fun z => ‖G ((r:ℂ)*z)‖^(4/3:ℝ))).trans
          (Cantor.InverseSpectral.Realization.circleAverage_comp_real_mul
            (fun w => ‖G w‖^(4/3:ℝ)) r))

end Cantor.Operators

#print axioms Cantor.Operators.finite_sum_local_rpow_bound
#print axioms Cantor.Operators.finite_rpow_moment_constant_ne_top
#print axioms Cantor.Operators.radial_norm_four_thirds_lintegral_eq
