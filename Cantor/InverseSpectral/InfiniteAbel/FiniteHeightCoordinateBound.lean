module

public import Cantor.InverseSpectral.InfiniteAbel.FiniteMartinSeparator
public import Cantor.InverseSpectral.Realization.Boundary.CriticalHeightLimit

/-! # Actual off-diagonal finite coordinates are bounded by their slit heights

The genuine finite spatial gap order fixes the boundary step. The proved
Martin separator controls the deviation on every other complete closed
gap, and the actual Martin gap maximum is its constructed slit height.
No density of the finite spectrum or harmonic-measure estimate is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem normalizedHarmonicCoordinate_deviation_le_height {N : ℕ} (D : FiniteGapData N)
    (k j : Fin N) (hjk : j ≠ k) {c C : ℝ} (hc : c ∈ Ioo (D.left k) (D.right k))
    (hC : 0 ≤ C) (hline : ∀ z : ℂ, z.re = c → 1 ≤ C * D.finiteMartin z)
    {x : ℝ} (hx : x ∈ Icc (D.left j) (D.right j)) :
    |D.normalizedHarmonicCoordinate k (x : ℂ) - D.normalizedHarmonicCoordinate k (D.left j : ℂ)| ≤
      C * D.finiteSlitHeight j := by
  obtain ⟨hleft, hright⟩ := D.normalizedHarmonicCoordinate_le_martin_separator k hc hC hline
  rw [D.normalizedHarmonicCoordinate_ofReal k (D.left j), D.firstKindNormalized_left_value]
  have hM := mul_le_mul_of_nonneg_left (D.finiteMartin_gap_le_tip j hx) hC
  rw [D.finiteMartin_criticalRoot_eq_height] at hM
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le), sub_zero,
      abs_of_nonneg (D.normalizedHarmonicCoordinate_nonneg k (x : ℂ))]
    apply (hleft (x : ℂ) (by simp only [ofReal_re]; linarith [D.separated j k hlt, hx.2, hc.1])).trans hM
  · rw [ite_eq_left hgt, abs_of_nonpos (by linarith [D.normalizedHarmonicCoordinate_le_one k (x : ℂ)])]
    have h := hright (x : ℂ) (by simp only [ofReal_re]; linarith [D.separated k j hgt, hx.1, hc.2])
    linarith

#print axioms normalizedHarmonicCoordinate_deviation_le_height

end Cantor.InverseSpectral.Realization.FiniteGapData
