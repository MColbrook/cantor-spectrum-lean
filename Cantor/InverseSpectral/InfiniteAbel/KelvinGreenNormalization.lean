module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenGlobal
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenRegularPart

/-! # Exact logarithmic normalization of the actual compact Green potential

Inversion sends the original pole -1 to infinity. The already
constructed harmonic regular part therefore gives an actual finite
limit of g(w)-log|w|, with coefficient exactly one. Conversely the
proved zero value of the compact Green function at zero gives actual
decay of the original negative-pole Green kernel at planar infinity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem tendsto_kelvinCoordinate_cobounded :
    Tendsto kelvinCoordinate (cobounded ℂ) (𝓝 (-1 : ℂ)) := by
  have h := (tendsto_inv₀_cobounded (α := ℂ)).sub_const (1 : ℂ)
  simp only [zero_sub] at h
  convert! h using 1

theorem tendsto_complexCompactification_cobounded :
    Tendsto (fun z : ℂ => (z+1)⁻¹) (cobounded ℂ) (𝓝 0) := by
  have hshift : Tendsto (fun z : ℂ => z+1) (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (b+1)] with z hz
    have h := norm_sub_le (z+1) (1 : ℂ)
    rw [show z+1-1 = z by ring, norm_one] at h
    linarith
  exact tendsto_inv₀_cobounded.comp hshift

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem originalKelvinGreen_logarithmic_normalization :
    Tendsto (fun w : ℂ => originalKelvinGreen D w-Real.log ‖w‖) (cobounded ℂ)
      (𝓝 (originalGreenRegularPart D (-1) (((-1 : ℝ) : ℂ)))) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hp : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  have hreg := (harmonicOnNhd_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hden0 hp _ hp).1.continuousAt
  have hφ : Tendsto kelvinCoordinate (cobounded ℂ) (𝓝 (((-1 : ℝ) : ℂ))) := by
    simpa only [ofReal_neg, ofReal_one] using tendsto_kelvinCoordinate_cobounded
  have hlim := hreg.tendsto.comp hφ
  apply hlim.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with w hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw
  have hne : kelvinCoordinate w ≠ ((-1 : ℝ) : ℂ) := by
    simpa only [ofReal_neg, ofReal_one] using kelvinCoordinate_ne_negative_one hw0
  change originalGreenRegularPart D (-1) (kelvinCoordinate w) = originalKelvinGreen D w-Real.log ‖w‖
  rw [originalGreenRegularPart_of_ne D (-1) hne, ofReal_neg, ofReal_one, sub_neg_eq_add]
  change originalDenjoyGreen D (-1) (kelvinCoordinate w)+Real.log ‖kelvinCoordinate w+1‖ =
    originalDenjoyGreen D (-1) (kelvinCoordinate w)-Real.log ‖w‖
  rw [show kelvinCoordinate w+1 = w⁻¹ by dsimp only [kelvinCoordinate]; ring,
    norm_inv, Real.log_inv]
  ring

theorem tendsto_originalGreen_negative_one_cobounded :
    Tendsto (originalDenjoyGreen D (-1)) (cobounded ℂ) (𝓝 0) := by
  have hlim := (originalKelvinGreen_tendsto_zero enum D labels ha hb hE hmin hk hk1 hden).comp
    tendsto_complexCompactification_cobounded
  apply hlim.congr'
  exact Eventually.of_forall (fun z => by
    change originalDenjoyGreen D (-1) (kelvinCoordinate ((z+1)⁻¹)) = originalDenjoyGreen D (-1) z
    congr 1
    simp only [kelvinCoordinate, inv_inv]
    ring)

#print axioms tendsto_kelvinCoordinate_cobounded
#print axioms tendsto_complexCompactification_cobounded
#print axioms originalKelvinGreen_logarithmic_normalization
#print axioms tendsto_originalGreen_negative_one_cobounded

end Cantor.InverseSpectral.InfiniteAbel
