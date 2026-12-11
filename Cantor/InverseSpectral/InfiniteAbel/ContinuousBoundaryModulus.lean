module

public import Cantor.InverseSpectral.InfiniteAbel.SubharmonicPositivePart
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # A genuine common boundary modulus for continuous nonzero traces

Subtracting a small constant above the actual boundary value makes the
positive part vanish on the nearby carrier. Actual harmonicity and
continuity make that positive part subharmonic through the carrier.
The proved scale-local density contraction gives a uniform modulus;
applying the result to both signs controls the absolute deviation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem uniform_continuous_trace_upper_modulus {K : Set ℝ} (hK : IsClosed K)
    {c R₀ eta M : ℝ} (hR₀ : 0 < R₀) (hη : 0 < eta) (hη1 : eta ≤ 1)
    (hden : ∀ r : ℝ, 0 < r → r ≤ R₀ →
      ENNReal.ofReal (eta*r) ≤ volume (K ∩ Ioo (c-r) (c+r)))
    {F : ℕ → ℂ → ℝ} (hFc : ∀ n, Continuous (F n))
    (hFH : ∀ n, HarmonicOnNhd (F n) (ball (c : ℂ) R₀ \ realCarrier K))
    (hFM : ∀ n z, F n z ≤ M) {g : ℂ → ℝ} (hg : Continuous g)
    (htrace : ∀ n, ∀ z ∈ realCarrier K, F n z = g z)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ n : ℕ, ∀ z : ℂ, ‖z-(c : ℂ)‖ ≤ delta →
      F n z-g (c : ℂ) < epsilon := by
  obtain ⟨d, hd, hgclose⟩ := Metric.continuousAt_iff.mp hg.continuousAt (epsilon/4) (by positivity)
  let R : ℝ := min R₀ (d/2)
  have hR : 0 < R := lt_min hR₀ (half_pos hd)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hgR {z : ℂ} (hz : ‖z-(c : ℂ)‖ ≤ R) : |g z-g (c : ℂ)| < epsilon/4 := by
    have hdist : dist z (c : ℂ) < d := by
      rw [dist_eq_norm]
      exact hz.trans_lt ((min_le_right R₀ (d/2)).trans_lt (half_lt_self hd))
    exact (by simpa only [Real.dist_eq] using hgclose hdist)
  let C : ℝ := g (c : ℂ)+epsilon/2
  let P : ℕ → ℂ → ℝ := fun n z => max (F n z-C) 0
  let B : ℝ := max (M-C) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hPc (n : ℕ) : Continuous (P n) := ((hFc n).sub continuous_const).max continuous_const
  have hPzero (n : ℕ) {z : ℂ} (hzK : z ∈ realCarrier K) (hzR : ‖z-(c : ℂ)‖ ≤ R) : P n z = 0 := by
    have hclose := (abs_lt.mp (hgR hzR)).2
    have hle : F n z ≤ C := by rw [htrace n z hzK]; dsimp only [C]; linarith
    exact max_eq_right (sub_nonpos.mpr hle)
  have hPH (n : ℕ) : SubharmonicOn (P n) (ball (c : ℂ) R) := by
    apply subharmonicOn_positivePart_through_carrier hK (hFc n)
      ((hFH n).mono (fun z hz => ⟨ball_subset_ball hRR hz.1, hz.2⟩))
    intro z hzK hzR
    have hclose := (abs_lt.mp (hgR (mem_ball_iff_norm.mp hzR).le)).2
    rw [htrace n z hzK]
    dsimp only [C]
    linarith
  have hPM (n : ℕ) (z : ℂ) : P n z ≤ B :=
    max_le_max (sub_le_sub_right (hFM n z) C) le_rfl
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator eta
  have hq : q ∈ Ioo (0 : ℝ) 1 := densityBarrier_contraction_mem_Ioo hη hη1
  have hp : Tendsto (fun m : ℕ => B*q^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul B
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hp).2 (epsilon/2) (half_pos hepsilon)).exists
  refine ⟨R/(8 : ℝ)^m, by positivity, fun n z hz => ?_⟩
  have hdecay := local_scale_homogeneous_boundary_geometric_decay hK hR hη hη1
    (fun r hr hrR => hden r hr (hrR.trans hRR)) (hPH n) (hPc n)
    (fun ξ hξ hξR => hPzero n hξ hξR) hB (fun w _ => hPM n w) m z hz
  have hle : F n z-C ≤ P n z := le_max_left _ _
  have hsmall : P n z < epsilon/2 := hdecay.trans_lt hm
  dsimp only [C] at hle
  linarith

theorem uniform_continuous_trace_modulus {K : Set ℝ} (hK : IsClosed K)
    {c R₀ eta M : ℝ} (hR₀ : 0 < R₀) (hη : 0 < eta) (hη1 : eta ≤ 1)
    (hden : ∀ r : ℝ, 0 < r → r ≤ R₀ →
      ENNReal.ofReal (eta*r) ≤ volume (K ∩ Ioo (c-r) (c+r)))
    {F : ℕ → ℂ → ℝ} (hFc : ∀ n, Continuous (F n))
    (hFH : ∀ n, HarmonicOnNhd (F n) (ball (c : ℂ) R₀ \ realCarrier K))
    (hFM : ∀ n z, |F n z| ≤ M) {g : ℂ → ℝ} (hg : Continuous g)
    (htrace : ∀ n, ∀ z ∈ realCarrier K, F n z = g z)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ n : ℕ, ∀ z : ℂ, ‖z-(c : ℂ)‖ ≤ delta →
      |F n z-g (c : ℂ)| < epsilon := by
  obtain ⟨d₁, hd₁, hu⟩ := uniform_continuous_trace_upper_modulus hK hR₀ hη hη1 hden hFc hFH
    (fun n z => (le_abs_self _).trans (hFM n z)) hg htrace hepsilon
  have hnegtrace : ∀ n, ∀ z ∈ realCarrier K, -F n z = -g z :=
    fun n z hz => congrArg Neg.neg (htrace n z hz)
  obtain ⟨d₂, hd₂, hl⟩ := uniform_continuous_trace_upper_modulus hK hR₀ hη hη1 hden
    (fun n => (hFc n).neg) (fun n => (hFH n).neg)
    (fun n z => (neg_le_abs _).trans (hFM n z)) hg.neg hnegtrace hepsilon
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun n z hz => ?_⟩
  have hupper := hu n z (hz.trans (min_le_left _ _))
  have hlower := hl n z (hz.trans (min_le_right _ _))
  change -F n z- -g (c : ℂ) < epsilon at hlower
  apply abs_lt.mpr
  constructor <;> linarith

#print axioms uniform_continuous_trace_upper_modulus
#print axioms uniform_continuous_trace_modulus

end Cantor.InverseSpectral.InfiniteAbel
