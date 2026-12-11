module

public import Cantor.InverseSpectral.InfiniteAbel.UniformMartinSeparator

/-! # Boundary coordinate moduli from actual Martin comparison

An eventual common separator comparison and an actual zero-boundary
Martin modulus imply the corresponding eventual step-coordinate modulus.
The proof uses the fixed separator's positive distance from the original
boundary point. Uniform homogeneity of varying finite spectra is absent.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem eventual_coordinate_modulus_of_martin_comparison
    {F M : ℕ → ℂ → ℝ} {c C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n z, F n z ∈ Icc (0 : ℝ) 1)
    (hcomp : ∀ᶠ n in atTop,
      (∀ z : ℂ, z.re < c → F n z ≤ C * M n z) ∧
        (∀ z : ℂ, c < z.re → 1 - F n z ≤ C * M n z))
    {x : ℂ} (hx : x.re ≠ c)
    (hmod : ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |M n z| < epsilon) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta →
        |F n z - if c < x.re then 1 else 0| < epsilon := by
  intro epsilon hepsilon
  let eta : ℝ := epsilon/(C+1)
  have hC1 : 0 < C+1 := by linarith
  have heta : 0 < eta := div_pos hepsilon hC1
  have heq : (C+1)*eta = epsilon := by dsimp only [eta]; field_simp
  obtain ⟨delta, hdelta, hsmall⟩ := hmod eta heta
  have hre (z : ℂ) : |z.re-x.re| ≤ dist z x := by
    simpa only [dist_eq_norm, sub_re] using Complex.abs_re_le_norm (z-x)
  rcases lt_or_gt_of_ne hx with hleft | hright
  · refine ⟨min delta ((c-x.re)/2), lt_min hdelta (by linarith), ?_⟩
    filter_upwards [hcomp, hsmall] with n hn hm z hz
    have hdz := hz.trans (min_le_right _ _)
    have hdiff := (abs_le.mp (hre z)).2
    have hside : z.re < c := by linarith
    have hM := hm z (hz.trans (min_le_left _ _))
    rw [ite_eq_right (not_lt.mpr hleft.le), sub_zero, abs_of_nonneg (hbound n z).1]
    have hc := (hn.1 z hside).trans (mul_le_mul_of_nonneg_left (le_abs_self (M n z)) hC)
    nlinarith
  · refine ⟨min delta ((x.re-c)/2), lt_min hdelta (by linarith), ?_⟩
    filter_upwards [hcomp, hsmall] with n hn hm z hz
    have hdz := hz.trans (min_le_right _ _)
    have hdiff := (abs_le.mp (hre z)).1
    have hside : c < z.re := by linarith
    have hM := hm z (hz.trans (min_le_left _ _))
    rw [ite_eq_left hright, abs_of_nonpos (by linarith [(hbound n z).2])]
    have hc := (hn.2 z hside).trans (mul_le_mul_of_nonneg_left (le_abs_self (M n z)) hC)
    nlinarith

#print axioms eventual_coordinate_modulus_of_martin_comparison

end Cantor.InverseSpectral.InfiniteAbel
