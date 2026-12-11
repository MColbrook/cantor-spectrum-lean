module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Exact constants in the Cantor-spectrum construction

These are arithmetic and geometric-series facts used in Sections 2–4 of
`cantor_spectrum_and_half_line.tex`. They do not assert existence of the geometric
sets or operators. Index `n : ℕ` below represents the paper's stage `n + 1`, so
the ratio `m / τ` is `2 ^ (-(n + 5))`.

The series proof reuses Mathlib's `hasSum_geometric_of_abs_lt_one`, from
`Mathlib/Analysis/SpecificLimits/Normed.lean` (Anatole Dedecker, Sébastien
Gouëzel, Yury Kudryashov, Dylan MacKenzie, Patrick Massot; Apache-2.0).
`norm_num`, `ring`, `field_simp`, and `linarith` produce kernel-checked proofs.
-/

public section

namespace Cantor

/-- The quotient of the stage count by the stage separation parameter.
The paper numbers stages starting at one; here its stage is `n + 1`. -/
theorem stage_ratio {m : ℝ} (hm : m ≠ 0) (n : ℕ) :
    m / ((2 : ℝ) ^ (n + 5) * m) = 1 / (2 : ℝ) ^ (n + 5) := by
  field_simp

/-- The exact sum of the stage ratios, with the paper's first stage numbered one. -/
theorem stage_ratio_hasSum :
    HasSum (fun n : ℕ => 1 / (2 : ℝ) ^ (n + 5)) (1 / 16 : ℝ) := by
  have hgeom := (hasSum_geometric_of_abs_lt_one (r := (1 / 2 : ℝ))
    (by norm_num)).mul_left (1 / 32 : ℝ)
  convert hgeom using 1
  · funext n
    rw [pow_add, one_div_pow]
    norm_num
  · norm_num

/-- The total density-loss coefficient from all stages is exactly `1/16`. -/
theorem stage_ratio_tsum :
    (∑' n : ℕ, 1 / (2 : ℝ) ^ (n + 5)) = (1 / 16 : ℝ) :=
  stage_ratio_hasSum.tsum_eq

/-- The small-radius density estimate in the geometric theorem is `7r/8`. -/
theorem small_radius_density_arithmetic (r : ℝ) :
    2 * r - r - 2 * r * (1 / 16) = (7 / 8 : ℝ) * r := by
  ring

/-- At radius `1/2`, the small-radius estimate has mass `7/16`. -/
theorem half_radius_density_arithmetic :
    (7 / 8 : ℝ) * (1 / 2) = (7 / 16 : ℝ) := by
  norm_num

/-- The radius-halving argument in the final Minkowski sum gives `7r/32`. -/
theorem clipped_density_arithmetic (r : ℝ) :
    (7 / 16 : ℝ) * (r / 2) = (7 / 32 : ℝ) * r := by
  ring

/-- A mass lower bound `7/16` implies the claimed large-radius bound for `r≤1`. -/
theorem large_radius_density_arithmetic {r mass : ℝ} (hr : r ≤ 1)
    (hmass : (7 / 16 : ℝ) ≤ mass) : (7 / 16 : ℝ) * r ≤ mass := by
  linarith

/-- Adding the spectral half-line preserves the `7/16` density estimate for
`r≥1` in the numerical inequality used by the paper. -/
theorem half_line_density_arithmetic {r : ℝ} (hr : 1 ≤ r) :
    (7 / 16 : ℝ) * r ≤ (7 / 16 : ℝ) + r - 1 := by
  linarith

/-- The strict norm budget used when assembling `k` copies of `u` and one `w`. -/
theorem potential_norm_budget {k u w eta : ℝ} (hk : 0 < k)
    (hu : u < eta / (2 * k)) (hw : w < eta / 2) :
    k * u + w < eta := by
  have hku := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hk)).mp hu
  nlinarith

/-- The normalization allowance `a=min(α/3,1/4)` leaves room for doubling the
potential norm while keeping the paper's strict target bound `α`. -/
theorem thin_norm_allowance {alpha : ℝ} (halpha : 0 < alpha) :
    2 * min (alpha / 3) (1 / 4 : ℝ) < alpha := by
  have hmin := min_le_left (alpha / 3) (1 / 4 : ℝ)
  linarith

end Cantor

#print axioms Cantor.stage_ratio
#print axioms Cantor.stage_ratio_hasSum
#print axioms Cantor.stage_ratio_tsum
#print axioms Cantor.small_radius_density_arithmetic
#print axioms Cantor.half_radius_density_arithmetic
#print axioms Cantor.clipped_density_arithmetic
#print axioms Cantor.large_radius_density_arithmetic
#print axioms Cantor.half_line_density_arithmetic
#print axioms Cantor.potential_norm_budget
#print axioms Cantor.thin_norm_allowance

