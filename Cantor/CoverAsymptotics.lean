module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Consequences of the covering condition

This file proves the analytic estimates used to select each geometric stage
in Theorem 3.1 of Colbrook's supplied manuscript. The ratio hypothesis is the
paper's actual covering condition. Its interval counts remain natural numbers,
and its real-power merging exponent is unchanged.

The proofs reuse Mathlib's ordinary real logarithm, real powers, exponential
limits and squeeze theorem. No numerical oracle or native-execution axiom is
used. The library is canonical Mathlib commit
56a005855ea17e0b0958f73ec801ae140b0a1679 (Apache-2.0).
-/

@[expose] public section

namespace Cantor

open Filter
open scoped Topology

/-- A uniform coefficient bounding the logarithmic stage cost. -/
noncomputable def coverCostCoefficient (q : ℝ) : ℝ :=
  2 * (Real.log (q+2) / Real.log 2 + 1) / Real.log 2

/-- Exactly the exponent in the interval-merging lemma. -/
noncomputable def coverMergeExponent (q m : ℝ) : ℝ :=
  Real.log (q*m+2) / Real.log 2

/-- The paper's stage length budget with separation parameter `q*m`. -/
noncomputable def coverStageLength (q m rho : ℝ) : ℝ :=
  2*rho*m^(coverMergeExponent q m)

/-- The length budget including its protection distance from old endpoints. -/
noncomputable def coverStageCost (q m rho : ℝ) : ℝ :=
  (1+q*m)*coverStageLength q m rho

theorem coverCostCoefficient_pos {q : ℝ} (hq : 0 < q) :
    0 < coverCostCoefficient q := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlq : 0 < Real.log (q+2) := Real.log_pos (by linarith)
  unfold coverCostCoefficient
  positivity

/-- The stage log cost grows at most quadratically in the logarithm of the
cover count. The constant depends only on the fixed stage multiplier. -/
theorem cover_stage_log_bound {q m rho : ℝ} (hq : 0 < q) (hm : 1 ≤ m)
    (hrho : 0 < rho) :
    Real.log (coverStageCost q m rho) ≤
      Real.log 2 - Real.log (1/rho) +
        coverCostCoefficient q * (Real.log (m+1))^2 := by
  have hm0 : 0 < m := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Real.log 2 ≤ Real.log (m+1) := Real.log_le_log (by norm_num) (by linarith)
  have ht0 : 0 ≤ Real.log (m+1) := le_trans hl2.le ht
  have hlm0 : 0 ≤ Real.log m := Real.log_nonneg hm
  have hlmt : Real.log m ≤ Real.log (m+1) := Real.log_le_log hm0 (by linarith)
  have hlq0 : 0 ≤ Real.log (q+2) := (Real.log_pos (by linarith : 1 < q+2)).le
  let c := Real.log (q+2) / Real.log 2 + 1
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hconstant : Real.log (q+2) ≤ (Real.log (q+2)/Real.log 2)*Real.log (m+1) := by
    have h := mul_le_mul_of_nonneg_left ht (div_nonneg hlq0 hl2.le)
    simpa only [div_mul_cancel₀ _ hl2.ne'] using h
  have hlqt : Real.log (q*m+2) ≤ c*Real.log (m+1) := by
    have hmul : q*m+2 ≤ (q+2)*(m+1) := by nlinarith
    have hlog := Real.log_le_log (by positivity : 0 < q*m+2) hmul
    rw [Real.log_mul (by positivity : q+2 ≠ 0) (by positivity : m+1 ≠ 0)] at hlog
    dsimp [c]
    nlinarith
  have hl1t : Real.log (1+q*m) ≤ c*Real.log (m+1) := by
    exact (Real.log_le_log (by positivity) (by linarith : 1+q*m ≤ q*m+2)).trans hlqt
  have hct : c*Real.log (m+1) ≤ (c/Real.log 2)*(Real.log (m+1))^2 := by
    have htprod := mul_le_mul_of_nonneg_right ht ht0
    have hscaled := mul_le_mul_of_nonneg_left htprod (div_nonneg hc0 hl2.le)
    have heq : (c/Real.log 2)*(Real.log 2*Real.log (m+1)) = c*Real.log (m+1) := by
      field_simp
    nlinarith
  have hp : coverMergeExponent q m * Real.log m ≤
      (c/Real.log 2)*(Real.log (m+1))^2 := by
    have hp0 : 0 ≤ coverMergeExponent q m := by
      dsimp [coverMergeExponent]
      exact div_nonneg (Real.log_nonneg (by nlinarith)) hl2.le
    have hpupper : coverMergeExponent q m ≤ (c/Real.log 2)*Real.log (m+1) := by
      dsimp [coverMergeExponent]
      have h := (div_le_div_iff_of_pos_right hl2).mpr hlqt
      simpa only [mul_div_assoc, div_mul_eq_mul_div] using h
    calc
      coverMergeExponent q m * Real.log m ≤
          ((c/Real.log 2)*Real.log (m+1))*Real.log (m+1) :=
        mul_le_mul hpupper hlmt hlm0 (by positivity)
      _ = _ := by ring
  have hcost : Real.log (coverStageCost q m rho) =
      Real.log (1+q*m) + Real.log 2 + Real.log rho +
        coverMergeExponent q m * Real.log m := by
    unfold coverStageCost coverStageLength
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hrho.ne', Real.log_rpow hm0]
    ring
  rw [hcost, one_div, Real.log_inv]
  unfold coverCostCoefficient
  change _ ≤ _ + (2*c/Real.log 2)*(Real.log (m+1))^2
  have hcoef : 2*c/Real.log 2 = 2*(c/Real.log 2) := by ring
  rw [hcoef]
  linarith [hl1t.trans hct]

/-- The paper's ratio hypothesis forces the logarithmic inverse scales to
diverge, even when the cover counts stay bounded. -/
theorem covering_log_tendsto {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hM : ∀ j, 1 ≤ M j)
    (hcover : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j : ℝ)+1))^2) atTop atTop) :
    Tendsto (fun j => Real.log (1/rho j)) atTop atTop := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2sq : 0 < (Real.log 2)^2 := sq_pos_of_pos hl2
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_atTop.mp hcover) (max (b/(Real.log 2)^2) 0)] with j hj
  have hm : (1:ℝ) ≤ M j := by exact_mod_cast hM j
  have ht : Real.log 2 ≤ Real.log ((M j : ℝ)+1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have htpos : 0 < Real.log ((M j : ℝ)+1) := hl2.trans_le ht
  have htsq : (Real.log 2)^2 ≤ (Real.log ((M j : ℝ)+1))^2 := by nlinarith
  have hratio := (le_div_iff₀ (sq_pos_of_pos htpos)).mp hj
  have hbase := (div_le_iff₀ hl2sq).mp (le_max_left (b/(Real.log 2)^2) 0)
  have hscaled := mul_le_mul_of_nonneg_left htsq (le_max_right (b/(Real.log 2)^2) 0)
  exact hbase.trans (hscaled.trans hratio)

/-- The exact stage protection cost tends to zero under the actual paper
covering condition, for each fixed positive stage multiplier. -/
theorem stage_cost_tendsto_zero {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hM : ∀ j, 1 ≤ M j) (hrho : ∀ j, 0 < rho j)
    (hcover : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j : ℝ)+1))^2) atTop atTop)
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun j => coverStageCost q (M j) (rho j)) atTop (𝓝 0) := by
  have hlog := covering_log_tendsto hM hcover
  have harg : Tendsto (fun j => Real.log 2 - Real.log (1/rho j)/2) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [(tendsto_atTop.mp hlog) (2*(Real.log 2-b))] with j hj
    linarith
  have hexp := Real.tendsto_exp_atBot.comp harg
  have hnonneg : ∀ j, 0 ≤ coverStageCost q (M j) (rho j) := by
    intro j
    have hr := hrho j
    have hm0 : (0:ℝ) < M j := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) (hM j))
    unfold coverStageCost coverStageLength
    positivity
  have hupper : ∀ᶠ j in atTop, coverStageCost q (M j) (rho j) ≤
      Real.exp (Real.log 2 - Real.log (1/rho j)/2) := by
    filter_upwards [(tendsto_atTop.mp hcover) (2*coverCostCoefficient q)] with j hj
    have hm : (1:ℝ) ≤ M j := by exact_mod_cast hM j
    have hm0 : (0:ℝ) < M j := by linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htpos : 0 < Real.log ((M j : ℝ)+1) := Real.log_pos (by linarith)
    have hratio := (le_div_iff₀ (sq_pos_of_pos htpos)).mp hj
    have hbound := cover_stage_log_bound hq hm (hrho j)
    have hpos : 0 < coverStageCost q (M j) (rho j) := by
      have hr := hrho j
      unfold coverStageCost coverStageLength
      positivity
    apply (Real.log_le_iff_le_exp hpos).mp
    nlinarith
  exact squeeze_zero' (Eventually.of_forall hnonneg) hupper hexp

/-- The stage length itself is no greater than its protection cost. -/
theorem cover_stage_length_le_cost {q m rho : ℝ} (hq : 0 < q) (hm : 1 ≤ m)
    (hrho : 0 < rho) : coverStageLength q m rho ≤ coverStageCost q m rho := by
  have hm0 : 0 < m := by linarith
  have hL : 0 ≤ coverStageLength q m rho := by unfold coverStageLength; positivity
  unfold coverStageCost
  nlinarith [mul_nonneg (mul_pos hq hm0).le hL]

/-- Both smallness requirements at a construction stage can therefore be met
at once. In particular, no divergence of M is required. -/
theorem stage_length_tendsto_zero {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hM : ∀ j, 1 ≤ M j) (hrho : ∀ j, 0 < rho j)
    (hcover : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j : ℝ)+1))^2) atTop atTop)
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun j => coverStageLength q (M j) (rho j)) atTop (𝓝 0) := by
  apply squeeze_zero _ _ (stage_cost_tendsto_zero hM hrho hcover hq)
  · intro j
    have hr := hrho j
    have hm0 : (0:ℝ) < M j := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) (hM j))
    unfold coverStageLength
    positivity
  · intro j
    exact cover_stage_length_le_cost hq (by exact_mod_cast hM j) (hrho j)

/-- Cover mass is dominated by the stage length with the exact merging
exponent; this uses only m≥1 and the positivity of the scale. -/
theorem cover_mass_le_stage_length {q m rho : ℝ} (hq : 0 < q) (hm : 1 ≤ m)
    (hrho : 0 < rho) : m*rho ≤ coverStageLength q m rho := by
  have hm0 : 0 < m := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 1 ≤ coverMergeExponent q m := by
    unfold coverMergeExponent
    apply (le_div_iff₀ hl2).mpr
    simpa using Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by nlinarith [mul_pos hq hm0] : 2 ≤ q*m+2)
  have hmp := Real.self_le_rpow_of_one_le hm hp
  have hmul := mul_le_mul_of_nonneg_left hmp hrho.le
  have hp0 := (Real.rpow_pos_of_pos hm0 (coverMergeExponent q m)).le
  unfold coverStageLength
  nlinarith [mul_nonneg hrho.le hp0]

/-- The total length of the original interval cover tends to zero. -/
theorem cover_mass_tendsto_zero {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hM : ∀ j, 1 ≤ M j) (hrho : ∀ j, 0 < rho j)
    (hcover : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j : ℝ)+1))^2) atTop atTop) :
    Tendsto (fun j => (M j : ℝ)*rho j) atTop (𝓝 0) := by
  apply squeeze_zero _ _ (stage_length_tendsto_zero hM hrho hcover (by norm_num : (0:ℝ)<1))
  · intro j
    have hm0 : (0:ℝ) ≤ M j := Nat.cast_nonneg _
    exact mul_nonneg hm0 (hrho j).le
  · intro j
    exact cover_mass_le_stage_length (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast hM j) (hrho j)

/-- The scale sequence tends to zero; it need not have been assumed separately
in the geometric theorem once the paper's ratio condition holds. -/
theorem covering_rho_tendsto_zero {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hM : ∀ j, 1 ≤ M j) (hrho : ∀ j, 0 < rho j)
    (hcover : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j : ℝ)+1))^2) atTop atTop) :
    Tendsto rho atTop (𝓝 0) := by
  apply squeeze_zero (fun j => (hrho j).le) _ (cover_mass_tendsto_zero hM hrho hcover)
  intro j
  have hm : (1:ℝ) ≤ M j := by exact_mod_cast hM j
  nlinarith [hrho j]

/-- Select arbitrarily late cover indices satisfying both strict stage bounds.
The scale hypotheses are precisely those available in the geometric theorem. -/
theorem exists_stage_smallness {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hM : ∀ j, 1 ≤ M j) (hrho : ∀ j, 0 < rho j)
    (hcover : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j : ℝ)+1))^2) atTop atTop)
    {q h epsilon : ℝ} (hq : 0 < q) (hh : 0 < h) (heps : 0 < epsilon)
    (N : ℕ) :
    ∃ j ≥ N, coverStageCost q (M j) (rho j) < h ∧
      coverStageLength q (M j) (rho j) < epsilon := by
  have hc : ∀ᶠ j in atTop, coverStageCost q (M j) (rho j) < h :=
    (stage_cost_tendsto_zero hM hrho hcover hq).eventually (eventually_lt_nhds hh)
  have hL : ∀ᶠ j in atTop, coverStageLength q (M j) (rho j) < epsilon :=
    (stage_length_tendsto_zero hM hrho hcover hq).eventually (eventually_lt_nhds heps)
  exact (hc.and (hL.and (eventually_ge_atTop N))).exists.imp fun j hj =>
    ⟨hj.2.2, hj.1, hj.2.1⟩

/-- The exact count obtained by adding k copies of a cover with at most cT
members, after rounding the latter bound up to a natural number. -/
noncomputable def thinCoverCount (c : ℝ) (k : ℕ) (T : ℝ) : ℕ :=
  ⌈c*T⌉₊ ^ k

/-- The exact interval length obtained from k-fold addition of the thin cover. -/
noncomputable def thinCoverScale (k : ℕ) (T : ℝ) : ℝ :=
  2*(k:ℝ)*Real.exp (-Real.sqrt T)

noncomputable def thinCoverLogA (c : ℝ) (k : ℕ) : ℝ :=
  Real.log 2 + (k:ℝ)*Real.log (c+1)

noncomputable def thinCoverLogB (k : ℕ) : ℝ := 2*(k:ℝ)

theorem thin_cover_count_pos {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) (k : ℕ) :
    1 ≤ thinCoverCount c k T := by
  have hT0 : 0 < T := by linarith
  have hz : 1 ≤ ⌈c*T⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (mul_pos hc hT0)).ne'
  unfold thinCoverCount
  exact one_le_pow₀ hz

/-- The rounded polynomial count has logarithm bounded linearly in log √T. -/
theorem thin_cover_log_bound {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) (k : ℕ) :
    Real.log ((thinCoverCount c k T : ℝ)+1) ≤
      thinCoverLogA c k + thinCoverLogB k*Real.log (Real.sqrt T) := by
  have hT0 : 0 < T := by linarith
  have hzNat : 1 ≤ ⌈c*T⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (mul_pos hc hT0)).ne'
  have hz : (1:ℝ) ≤ ⌈c*T⌉₊ := by exact_mod_cast hzNat
  have hz0 : (0:ℝ) < ⌈c*T⌉₊ := by linarith
  have hzupper : (⌈c*T⌉₊ : ℝ) ≤ (c+1)*T := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ c*T by positivity)).le
    nlinarith
  have hpow : (1:ℝ) ≤ (⌈c*T⌉₊ : ℝ)^k := one_le_pow₀ hz
  have hlog : Real.log ((⌈c*T⌉₊ : ℝ)^k+1) ≤
      Real.log (2*(⌈c*T⌉₊ : ℝ)^k) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  have hzlog := Real.log_le_log hz0 hzupper
  rw [Real.log_mul (by positivity : c+1 ≠ 0) hT0.ne'] at hzlog
  have hscaled := mul_le_mul_of_nonneg_left hzlog (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hlogsqrt := Real.log_sqrt hT0.le
  unfold thinCoverCount thinCoverLogA thinCoverLogB
  push_cast
  nlinarith

/-- The squared count logarithm is negligible compared with √T for precisely
the rounded counts arising from the thin-spectrum covers. -/
theorem thin_log_square_div_sqrt_tendsto_zero {c : ℝ} (hc : 0 < c) (k : ℕ)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => (Real.log ((thinCoverCount c k (T j) : ℝ)+1))^2 /
      Real.sqrt (T j)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun j => Real.sqrt (T j)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hT
  have hinv : Tendsto (fun j => (Real.sqrt (T j))⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hlogsmall : Tendsto (fun j => (Real.log (Real.sqrt (T j)))^2 /
      Real.sqrt (T j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hsqrt
  have hupperlimit : Tendsto (fun j =>
      2*(thinCoverLogA c k)^2*(Real.sqrt (T j))⁻¹ +
      2*(thinCoverLogB k)^2*((Real.log (Real.sqrt (T j)))^2/Real.sqrt (T j)))
      atTop (𝓝 0) := by
    simpa using (hinv.const_mul (2*(thinCoverLogA c k)^2)).add
      (hlogsmall.const_mul (2*(thinCoverLogB k)^2))
  have hnonneg : ∀ j, 0 ≤ (Real.log ((thinCoverCount c k (T j) : ℝ)+1))^2 /
      Real.sqrt (T j) := fun j => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hupper : ∀ᶠ j in atTop,
      (Real.log ((thinCoverCount c k (T j) : ℝ)+1))^2 /Real.sqrt (T j) ≤
      2*(thinCoverLogA c k)^2*(Real.sqrt (T j))⁻¹ +
      2*(thinCoverLogB k)^2*((Real.log (Real.sqrt (T j)))^2/Real.sqrt (T j)) := by
    filter_upwards [(tendsto_atTop.mp hT) 1] with j hj
    have hsqrtpos : 0 < Real.sqrt (T j) := Real.sqrt_pos.mpr (by linarith)
    have hbound := thin_cover_log_bound hc hj k
    have ht0 : 0 ≤ Real.log ((thinCoverCount c k (T j) : ℝ)+1) :=
      Real.log_nonneg (by norm_cast; omega)
    have hu0 : 0 ≤ thinCoverLogA c k + thinCoverLogB k*Real.log (Real.sqrt (T j)) :=
      ht0.trans hbound
    have hsquare : (Real.log ((thinCoverCount c k (T j) : ℝ)+1))^2 ≤
        2*(thinCoverLogA c k)^2+2*(thinCoverLogB k)^2*(Real.log (Real.sqrt (T j)))^2 := by
      nlinarith [sq_nonneg (thinCoverLogA c k-thinCoverLogB k*Real.log (Real.sqrt (T j))),
        mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hu0 ht0)]
    calc
      _ ≤ (2*(thinCoverLogA c k)^2+
          2*(thinCoverLogB k)^2*(Real.log (Real.sqrt (T j)))^2)/Real.sqrt (T j) :=
        (div_le_div_iff_of_pos_right hsqrtpos).mpr hsquare
      _ = _ := by ring
  exact squeeze_zero' (Eventually.of_forall hnonneg) hupper hupperlimit

/-- The thin cover scale is positive for every parameter T when k is positive. -/
theorem thin_cover_scale_pos {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    0 < thinCoverScale k T := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hk)
  unfold thinCoverScale
  positivity

/-- The logarithmic inverse scale is exactly the square-root rate minus its
fixed normalization term. -/
theorem thin_cover_scale_log {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    Real.log (1/thinCoverScale k T) = Real.sqrt T-Real.log (2*(k:ℝ)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hk)
  unfold thinCoverScale
  rw [one_div, Real.log_inv, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- The exact thin-cover scale tends to zero along every divergent period
sequence. -/
theorem thin_cover_scale_tendsto_zero (k : ℕ) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => thinCoverScale k (T j)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun j => -Real.sqrt (T j)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hT)
  have he := Real.tendsto_exp_atBot.comp hneg
  simpa [thinCoverScale, Function.comp_def] using he.const_mul (2*(k:ℝ))

/-- The exact rounded cover counts and lengths supplied by k-fold addition
of the thin spectrum satisfy the geometric theorem's covering condition.
No subsequence growth rate beyond T→∞ is assumed. -/
theorem thin_covering_ratio_tendsto_atTop {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => Real.log (1/thinCoverScale k (T j)) /
      (Real.log ((thinCoverCount c k (T j) : ℝ)+1))^2) atTop atTop := by
  have hsmall := thin_log_square_div_sqrt_tendsto_zero hc k hT
  have hsqrt := Real.tendsto_sqrt_atTop.comp hT
  apply tendsto_atTop.mpr
  intro b
  let u := max b 1
  have hu : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right b 1)
  have heps : 0 < (1:ℝ)/(2*u) := by positivity
  have hsmall' : ∀ᶠ j in atTop,
      (Real.log ((thinCoverCount c k (T j) : ℝ)+1))^2/Real.sqrt (T j) < 1/(2*u) :=
    hsmall.eventually (eventually_lt_nhds heps)
  filter_upwards [hsmall', (tendsto_atTop.mp hT) 1,
    (tendsto_atTop.mp hsqrt) (2*Real.log (2*(k:ℝ)))] with j hj hTj hsqrtj
  change 2*Real.log (2*(k:ℝ)) ≤ Real.sqrt (T j) at hsqrtj
  have hx : 0 < Real.sqrt (T j) := Real.sqrt_pos.mpr (by linarith)
  have hM : 1 ≤ thinCoverCount c k (T j) := thin_cover_count_pos hc hTj k
  have hMreal : (1:ℝ) ≤ thinCoverCount c k (T j) := by exact_mod_cast hM
  have ht : 0 < Real.log ((thinCoverCount c k (T j) : ℝ)+1) :=
    Real.log_pos (by linarith)
  have hmul := (div_lt_div_iff₀ hx (show 0 < 2*u by positivity)).mp hj
  have hbu : b ≤ u := le_max_left _ _
  have hscaled := mul_le_mul_of_nonneg_right hbu
    (sq_nonneg (Real.log ((thinCoverCount c k (T j) : ℝ)+1)))
  rw [thin_cover_scale_log hk]
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  nlinarith

/-- Finitely many initial thin covers can be discarded to obtain the exact
positive-count and (0,1)-scale domains required by the geometric theorem. -/
theorem thin_cover_eventually_admissible {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    ∀ᶠ j in atTop, 1 ≤ thinCoverCount c k (T j) ∧
      0 < thinCoverScale k (T j) ∧ thinCoverScale k (T j) < 1 := by
  have hs : ∀ᶠ j in atTop, thinCoverScale k (T j) < 1 :=
    (thin_cover_scale_tendsto_zero k hT).eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [(tendsto_atTop.mp hT) 1, hs] with j hj hs
  exact ⟨thin_cover_count_pos hc hj k, thin_cover_scale_pos hk _, hs⟩

#print axioms coverCostCoefficient_pos
#print axioms cover_stage_log_bound
#print axioms covering_log_tendsto
#print axioms stage_cost_tendsto_zero
#print axioms cover_stage_length_le_cost
#print axioms stage_length_tendsto_zero
#print axioms cover_mass_le_stage_length
#print axioms cover_mass_tendsto_zero
#print axioms covering_rho_tendsto_zero
#print axioms exists_stage_smallness
#print axioms thin_cover_count_pos
#print axioms thin_cover_log_bound
#print axioms thin_log_square_div_sqrt_tendsto_zero
#print axioms thin_cover_scale_pos
#print axioms thin_cover_scale_log
#print axioms thin_cover_scale_tendsto_zero
#print axioms thin_covering_ratio_tendsto_atTop
#print axioms thin_cover_eventually_admissible

end Cantor
