module

public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.LocalMeasureOrder

/-! # Two actual finite measures: compact-test ratios localize to sets

Local compact-test order is applied twice to nonnegative scalar multiples
of the genuine measures. The conclusion retains real cross-products,
including zero masses; no division, AC or density premise is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal CompactlySupported

theorem local_set_domination_of_compact_tests {nu mu : Measure ℝ}
    [IsFiniteMeasure nu] [IsFiniteMeasure mu] {U : Set ℝ} (hU : IsOpen U)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ f : C_c(ℝ, ℝ), (∀ x, 0 ≤ f x) → tsupport f ⊆ U →
      a*(∫ x, f x ∂nu) ≤ b*(∫ x, f x ∂mu))
    {F : Set ℝ} (hF : MeasurableSet F) (hFs : F ⊆ U) :
    a*nu.real F ≤ b*mu.real F := by
  let aa : ℝ≥0 := ⟨a, ha⟩
  let bb : ℝ≥0 := ⟨b, hb⟩
  have haaval : (aa : ℝ) = a := rfl
  have hbbval : (bb : ℝ) = b := rfl
  have ho : (aa • nu).restrict U ≤ (bb • mu).restrict U := by
    apply restrict_le_of_nonneg_integral_compact_tests hU
    intro f hf hfs
    simpa only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, haaval, hbbval]
      using h f hf hfs
  have hv := ENNReal.toReal_mono (measure_ne_top ((bb • mu).restrict U) F)
    (Measure.le_iff'.mp ho F)
  have hFU : F ∩ U = F := inter_eq_left.mpr hFs
  simpa only [Measure.real, Measure.restrict_apply hF, hFU, smul_apply,
    ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, haaval, hbbval] using hv

theorem local_cross_measure_domination_of_compact_tests {nu mu : Measure ℝ}
    [IsFiniteMeasure nu] [IsFiniteMeasure mu] {U : Set ℝ} (hU : IsOpen U)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ f g : C_c(ℝ, ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      tsupport f ⊆ U → tsupport g ⊆ U →
      (∫ x, f x ∂nu)*(∫ x, g x ∂mu) ≤
        A*(∫ x, f x ∂mu)*(∫ x, g x ∂nu))
    {F G : Set ℝ} (hF : MeasurableSet F) (hFs : F ⊆ U)
    (hG : MeasurableSet G) (hGs : G ⊆ U) :
    nu.real F*mu.real G ≤ A*mu.real F*nu.real G := by
  have hfixed (g : C_c(ℝ, ℝ)) (hg : ∀ x, 0 ≤ g x) (hgs : tsupport g ⊆ U) :
      nu.real F*(∫ x, g x ∂mu) ≤ A*mu.real F*(∫ x, g x ∂nu) := by
    have ht := local_set_domination_of_compact_tests (nu:=nu) (mu:=mu) hU
      (integral_nonneg hg) (mul_nonneg hA (integral_nonneg hg))
      (fun f hf hfs => by
        convert h f g hf hg hfs hgs using 1 <;> ring) hF hFs
    convert ht using 1 <;> ring
  exact local_set_domination_of_compact_tests (nu:=mu) (mu:=nu) hU
    measureReal_nonneg (mul_nonneg hA measureReal_nonneg) hfixed hG hGs

#print axioms local_set_domination_of_compact_tests
#print axioms local_cross_measure_domination_of_compact_tests

end Cantor.InverseSpectral.DirectCauchy
