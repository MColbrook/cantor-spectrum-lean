module

public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicLocalTests
public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.TwoMeasureLocalization

/-! # Actual original harmonic-measure comparison on measurable local sets

The genuine original PDE comparison supplies the compact-test premise.
Twice actual local measure order extends it to all measurable sets. The
physical version retains the same uniform constant at every centre,
radius and point at distance at least four radii; no density or positive
denominator assumption occurs.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_harmonic_measure_local_set_comparison {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (nu : ℂ → Measure (compactSpectrum E))
    (hnu : ∀ p, IsHarmonicMeasureAtPoint (compactSpectrum E) p (nu p)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c r : ℝ, 0 < r → ∀ z : ℂ, 2 ≤ ‖z‖ →
      ∀ F G : Set ℝ, MeasurableSet F → F ⊆ ball c r →
        MeasurableSet G → G ⊆ ball c r →
        ((nu (denjoySimilarity c (2*r) z)).map Subtype.val).real F*(mu.map Subtype.val).real G ≤
          A*(mu.map Subtype.val).real F*((nu (denjoySimilarity c (2*r) z)).map Subtype.val).real G := by
  obtain ⟨A,hA,hcomp⟩ :=
    actual_original_harmonic_measure_local_test_comparison hE hmin hU hk hden mu hmu nu hnu
  refine ⟨A,hA,?_⟩
  intro c r hr z hz F G hF hFs hG hGs
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsProbabilityMeasure (nu (denjoySimilarity c (2*r) z)) :=
    (hnu (denjoySimilarity c (2*r) z)).1
  exact local_cross_measure_domination_of_compact_tests isOpen_ball (zero_le_one.trans hA)
    (hcomp c r hr z hz) hF hFs hG hGs

theorem actual_original_harmonic_measure_physical_local_set_comparison {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (nu : ℂ → Measure (compactSpectrum E))
    (hnu : ∀ p, IsHarmonicMeasureAtPoint (compactSpectrum E) p (nu p)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c r : ℝ, 0 < r → ∀ p : ℂ, 4*r ≤ ‖p-(c:ℂ)‖ →
      ∀ F G : Set ℝ, MeasurableSet F → F ⊆ ball c r →
        MeasurableSet G → G ⊆ ball c r →
        ((nu p).map Subtype.val).real F*(mu.map Subtype.val).real G ≤
          A*(mu.map Subtype.val).real F*((nu p).map Subtype.val).real G := by
  obtain ⟨A,hA,hcomp⟩ :=
    actual_original_harmonic_measure_local_set_comparison hE hmin hU hk hden mu hmu nu hnu
  refine ⟨A,hA,?_⟩
  intro c r hr p hp F G hF hFs hG hGs
  let z : ℂ := (2*r)⁻¹ • (p-(c:ℂ))
  have hnorm : 2 ≤ ‖z‖ := by
    have h : (2:ℝ) ≤ ‖p-(c:ℂ)‖/(2*r) :=
      (le_div_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith)
    change 2 ≤ ‖(2*r)⁻¹ • (p-(c:ℂ))‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2*r))]
    simpa only [div_eq_mul_inv,mul_comm] using h
  have hT : denjoySimilarity c (2*r) z = p := by
    dsimp only [denjoySimilarity,z]
    rw [smul_smul,mul_inv_cancel₀ (by positivity : (2*r:ℝ) ≠ 0),one_smul,add_sub_cancel]
  have h := hcomp c r hr z hnorm F G hF hFs hG hGs
  simpa only [hT] using h

#print axioms actual_original_harmonic_measure_local_set_comparison
#print axioms actual_original_harmonic_measure_physical_local_set_comparison

end Cantor.InverseSpectral.DirectCauchy
