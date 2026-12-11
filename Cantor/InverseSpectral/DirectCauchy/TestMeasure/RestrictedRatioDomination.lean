module

public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.TwoMeasureLocalization

/-! # Local set ratios give actual restricted-measure domination

The probability mass bound removes the factor mu(G). A positive actual
nu(G) permits division, explicitly at this later step. The result is
measure domination, followed by the literal integral inequality for
nonnegative nu-integrable functions vanishing off G.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

theorem restrict_measure_le_of_local_set_ratio {mu nu : Measure ℝ}
    [IsProbabilityMeasure mu] [IsFiniteMeasure nu] {G : Set ℝ} (hG : MeasurableSet G)
    {A : ℝ} (hA : 0 ≤ A) (hnuG : 0 < nu.real G)
    (hratio : ∀ F : Set ℝ, MeasurableSet F → F ⊆ G →
      mu.real F*nu.real G ≤ A*nu.real F*mu.real G) :
    mu.restrict G ≤ ENNReal.ofReal (A/nu.real G) • nu := by
  apply Measure.le_iff.mpr
  intro S hS
  have hSG : MeasurableSet (S ∩ G) := hS.inter hG
  have hmass := hratio (S ∩ G) hSG inter_subset_right
  have hsmall : A*nu.real (S ∩ G)*mu.real G ≤ A*nu.real (S ∩ G) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (measureReal_le_one (μ:=mu) (s:=G))
        (mul_nonneg hA measureReal_nonneg)
  have hnuS : A*nu.real (S ∩ G) ≤ A*nu.real S :=
    mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) hA
  have hreal : mu.real (S ∩ G) ≤ (A/nu.real G)*nu.real S := by
    calc
      _ ≤ (A*nu.real S)/nu.real G :=
        (le_div_iff₀ hnuG).mpr (hmass.trans (hsmall.trans hnuS))
      _ = _ := by ring
  have hrfin : (ENNReal.ofReal (A/nu.real G) • nu) S < ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top nu S)
  apply (ENNReal.toReal_le_toReal (by finiteness) hrfin.ne).mp
  rw [Measure.restrict_apply hS, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hA hnuG.le)]
  exact hreal

theorem integral_le_of_supported_local_set_ratio {mu nu : Measure ℝ}
    [IsProbabilityMeasure mu] [IsFiniteMeasure nu] {G : Set ℝ} (hG : MeasurableSet G)
    {A : ℝ} (hA : 0 ≤ A) (hnuG : 0 < nu.real G)
    (hratio : ∀ F : Set ℝ, MeasurableSet F → F ⊆ G →
      mu.real F*nu.real G ≤ A*nu.real F*mu.real G)
    {f : ℝ → ℝ} (hfi : Integrable f nu) (hf0 : ∀ x, 0 ≤ f x)
    (hfs : ∀ x ∉ G, f x = 0) :
    (∫ x, f x ∂mu) ≤ (A/nu.real G)*(∫ x, f x ∂nu) := by
  have hle := restrict_measure_le_of_local_set_ratio hG hA hnuG hratio
  have hi : Integrable f (ENNReal.ofReal (A/nu.real G) • nu) :=
    hfi.smul_measure ENNReal.ofReal_ne_top
  calc
    (∫ x, f x ∂mu) = ∫ x in G, f x ∂mu :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hfs).symm
    _ ≤ ∫ x, f x ∂(ENNReal.ofReal (A/nu.real G) • nu) :=
      integral_mono_measure hle (ae_of_all _ hf0) hi
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg hA hnuG.le), smul_eq_mul]

#print axioms restrict_measure_le_of_local_set_ratio
#print axioms integral_le_of_supported_local_set_ratio

end Cantor.InverseSpectral.DirectCauchy
