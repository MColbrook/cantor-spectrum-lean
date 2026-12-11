module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenNormalization
public import Cantor.InverseSpectral.Realization.Boundary.UnboundedComparison
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-! # Genuine Schwarz symmetry of the constructed Kelvin Green potential

The potential and its reflected copy have the same zero carrier trace
and the same actual coefficient-one logarithmic normalization. Their
difference tends to zero at planar infinity. The proved unbounded
maximum principle therefore gives equality, without assuming symmetry
or a logarithmic-potential measure representation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal ComplexConjugate

theorem conjugation_symmetry_of_logarithmic_growth {K : Set ℝ} (hK : IsClosed K)
    {g : ℂ → ℝ} (hc : Continuous g) (hh : HarmonicOnNhd g (realCarrier K)ᶜ)
    (hb : ∀ z ∈ realCarrier K, g z = 0) {C : ℝ}
    (ht : Tendsto (fun z : ℂ => g z-Real.log ‖z‖) (cobounded ℂ) (𝓝 C)) :
    ∀ z : ℂ, g (conj z) = g z := by
  have hcarrier (z : ℂ) : conj z ∈ realCarrier K ↔ z ∈ realCarrier K := by
    change (conj z).im=0 ∧ (conj z).re∈K ↔ z.im=0 ∧ z.re∈K
    simp only [Complex.conj_im, Complex.conj_re, neg_eq_zero]
  have hconj : HarmonicOnNhd (fun z => g (conj z)) (realCarrier K)ᶜ := by
    intro z hz
    have hcz : conj z ∈ (realCarrier K)ᶜ := fun h => hz ((hcarrier z).mp h)
    simpa only [Function.comp_def, Complex.conjLIE_apply] using!
      (harmonicAt_comp_linearIsometryEquiv_right_iff Complex.conjLIE).mpr (hh _ hcz)
  have hconjInfty : Tendsto (conj : ℂ → ℂ) (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_conj] using tendsto_norm_cobounded_atTop (E := ℂ)
  have htail : Tendsto (fun z : ℂ => g z-g (conj z)) (cobounded ℂ) (𝓝 0) := by
    have h := ht.sub (ht.comp hconjInfty)
    have ht0 : Tendsto (fun z : ℂ => (g z-Real.log ‖z‖)-((fun z => g z-Real.log ‖z‖) ∘ conj) z)
        (cobounded ℂ) (𝓝 0) := by simpa only [sub_self] using h
    apply ht0.congr'
    filter_upwards with z
    simp only [Function.comp_def, Complex.norm_conj]
    ring
  have hcontinuous : Continuous (fun z : ℂ => g z-g (conj z)) := hc.sub (hc.comp Complex.continuous_conj)
  have hzero : ∀ z ∈ realCarrier K, g z-g (conj z) = 0 := by
    intro z hz
    rw [hb z hz, hb _ ((hcarrier z).mpr hz), sub_self]
  have hle := subharmonic_nonpos_of_zero_cobounded (isClosed_realCarrier hK)
    (hh.sub hconj).subharmonicOn hcontinuous (fun z hz => (hzero z hz).le) htail
  have hge := subharmonic_nonpos_of_zero_cobounded (isClosed_realCarrier hK)
    (hconj.sub hh).subharmonicOn ((hc.comp Complex.continuous_conj).sub hc)
    (fun z hz => by
      change g (conj z)-g z ≤ 0
      rw [hb _ ((hcarrier z).mpr hz), hb z hz, sub_self])
    (by
      convert! htail.neg using 1 <;> simp only [neg_sub, neg_zero]
      funext z
      rfl)
  intro z
  have hl := hle z
  have hg := hge z
  change g z-g (conj z) ≤ 0 at hl
  change g (conj z)-g z ≤ 0 at hg
  linarith

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem originalKelvinGreen_conj (z : ℂ) : originalKelvinGreen D (conj z) = originalKelvinGreen D z :=
  conjugation_symmetry_of_logarithmic_growth (isClosed_compactSpectrum hE hmin)
    (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden)
    (harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden)
    (fun _ hz => originalKelvinGreen_zero_on_carrier enum D labels ha hb hmin hz)
    (originalKelvinGreen_logarithmic_normalization enum D labels ha hb hE hmin hU hk hk1 hden) z

theorem originalGreen_negative_one_conj (z : ℂ) :
    originalDenjoyGreen D (-1) (conj z) = originalDenjoyGreen D (-1) z := by
  have h := originalKelvinGreen_conj enum D labels ha hb hE hmin hU hk hk1 hden ((z+1)⁻¹)
  simpa [originalKelvinGreen, kelvinCoordinate] using h

#print axioms conjugation_symmetry_of_logarithmic_growth
#print axioms originalKelvinGreen_conj
#print axioms originalGreen_negative_one_conj

end Cantor.InverseSpectral.InfiniteAbel
