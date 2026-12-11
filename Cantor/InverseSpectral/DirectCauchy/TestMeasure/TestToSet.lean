module

public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.LocalMeasureOrder
public import Mathlib.Topology.UrysohnsLemma

/-! # Continuous compact tests imply domination on every measurable subset

First local compact-test order gives the inequality with any fixed test
g. Genuine Urysohn cutoffs on compact subsets of the ball approximate its
mu-mass from below. Actual regularity of a finite Borel measure on R
then replaces the integral of g by the full ball mass.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal CompactlySupported

theorem set_domination_with_test_g {K : Set ℝ} (hK : IsCompact K)
    (mu : Measure ℝ) [IsFiniteMeasure mu] {C : ℝ} (hC : 0 ≤ C)
    (hdom : HasBallTestDomination K mu C) {c r : ℝ} (hc : c ∈ K)
    (hr : 0 < r) (hr1 : r ≤ 1) (g : C_c(ℝ, ℝ))
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hgs : tsupport g ⊆ ball c r)
    {F : Set ℝ} (hF : MeasurableSet F) (hFs : F ⊆ ball c r) :
    (∫ x, g x ∂mu)*volume.real (K ∩ F) ≤ C*r*mu.real F := by
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  let b : ℝ≥0 := ⟨∫ x, g x ∂mu, integral_nonneg (fun x => (hg x).1)⟩
  let q : ℝ≥0 := ⟨C*r, mul_nonneg hC hr.le⟩
  have hbval : (b : ℝ) = ∫ x, g x ∂mu := rfl
  have hqval : (q : ℝ) = C*r := rfl
  let nu : Measure ℝ := b • volume.restrict K
  let eta : Measure ℝ := q • mu
  have ho : nu.restrict (ball c r) ≤ eta.restrict (ball c r) := by
    apply restrict_le_of_nonneg_integral_compact_tests isOpen_ball
    intro f hf hfs
    have ht := hdom c hc r hr hr1 f g hf hg hfs hgs
    simpa only [nu, eta, integral_smul_nnreal_measure, NNReal.smul_def,
      smul_eq_mul, hbval, hqval] using ht
  have hv := ENNReal.toReal_mono (measure_ne_top (eta.restrict (ball c r)) F)
    (Measure.le_iff'.mp ho F)
  have hFU : F ∩ ball c r = F := inter_eq_left.mpr hFs
  simpa only [Measure.real, Measure.restrict_apply hF, hFU, nu, eta,
    Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal,
    hbval, hqval, inter_comm] using hv

theorem ball_measure_domination_of_test_domination {K : Set ℝ} (hK : IsCompact K)
    (mu : Measure ℝ) [IsFiniteMeasure mu] {C : ℝ} (hC : 0 ≤ C)
    (hdom : HasBallTestDomination K mu C) : HasBallMeasureDomination K mu C := by
  intro c hc r hr hr1 F hF hFs
  let v : ℝ := volume.real (K ∩ F)
  let q : ℝ := C*r*mu.real F
  have hv : 0 ≤ v := measureReal_nonneg
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcompact (A : Set ℝ) (hA : IsCompact A) (hAs : A ⊆ ball c r) :
      mu.real A*v ≤ q := by
    obtain ⟨g, hgA, hgc, hgs, hg⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hA isOpen_ball hAs
    let gC : C_c(ℝ, ℝ) := ⟨g, hgc⟩
    have hb : mu.real A ≤ ∫ x, gC x ∂mu := by
      have h : mu A ≤ ENNReal.ofReal (∫ x, gC x ∂mu) :=
        (gC.integrable (μ:=mu)).measure_le_integral (ae_of_all _ (fun x => (hg x).1))
        (fun x hx => (hgA hx).ge)
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      have hgnn (x : ℝ) : 0 ≤ gC x := (hg x).1
      have hgi : 0 ≤ ∫ x, gC x ∂mu := integral_nonneg hgnn
      rw [ENNReal.toReal_ofReal hgi] at ht
      exact ht
    exact (mul_le_mul_of_nonneg_right hb hv).trans
      (set_domination_with_test_g hK mu hC hdom hc hr hr1 gC hg hgs hF hFs)
  by_cases hv0 : v = 0
  · change mu.real (ball c r)*v ≤ q
    simpa only [hv0, mul_zero] using hq
  · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hm : mu (ball c r) ≤ ENNReal.ofReal (q/v) := by
      rw [isOpen_ball.measure_eq_iSup_isCompact mu]
      refine iSup_le fun A => iSup_le fun hAs => iSup_le fun hA => ?_
      have h := (le_div_iff₀ hvpos).mpr (hcompact A hA hAs)
      rw [← ofReal_measureReal (μ:=mu) (s:=A)]
      exact ENNReal.ofReal_le_ofReal h
    have hmreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (div_nonneg hq hv)] at hmreal
    exact (le_div_iff₀ hvpos).mp hmreal

#print axioms set_domination_with_test_g
#print axioms ball_measure_domination_of_test_domination

end Cantor.InverseSpectral.DirectCauchy
