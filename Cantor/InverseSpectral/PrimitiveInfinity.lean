/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors; generalized by Codex (AI).
-/
module

public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Infinity.Basic
public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-! # Limits of primitives with integrable power decay in the upper half-plane

Generalization of the pinned canonical TauCeti SC infinity proof: only the
actual derivative and its bound are used. The same three affine path legs
prove the Cauchy criterion. This will apply to the Abelian product remainder
after its exact asymptotics are established; no such application is asserted
by this general analytic lemma.

Attribution: TauCeti SchwarzChristoffel/Primitive.lean and
SchwarzChristoffel/Infinity/Basic.lean at revision
2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0. The generation command is
`python3 scripts/generalize_primitive_infinity.py`.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral

open Bornology Complex Filter MeasureTheory Set Topology UpperHalfPlane

variable {F f : ℂ→ℂ} {S : ℝ}

theorem norm_primitive_sub_le_integral (hder : ∀z∈upperHalfPlaneSet, HasDerivAt F (f z) z)
    {α β : ℝ} (hab : α ≤ β) {c v : ℂ} {B : ℝ → ℝ}
    (hmem : ∀ s ∈ Icc α β, c + (s : ℂ) * v ∈ upperHalfPlaneSet)
    (hB : ∀ s ∈ Icc α β,
      ‖v‖ * ‖f (c + (s : ℂ) * v)‖ ≤ B s)
    (hBi : IntervalIntegrable B volume α β) :
    ‖F (c + (β : ℂ) * v) -
        F (c + (α : ℂ) * v)‖ ≤ ∫ s in α..β, B s := by
  have hderiv : ∀ s ∈ Icc α β,
      HasDerivAt (fun s : ℝ => F (c + (s : ℂ) * v))
        (v * f (c + (s : ℂ) * v)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => c + (s : ℂ) * v) v s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const v).const_add c
    have h2 := hder _ (hmem s hs)
    simpa [Function.comp_def, smul_eq_mul] using h2.scomp s h1
  have hfc : ContinuousOn
      (fun s : ℝ => F (c + (s : ℂ) * v)) (Icc α β) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  have hfd : DifferentiableOn ℝ
      (fun s : ℝ => F (c + (s : ℂ) * v)) (Ioo α β) :=
    fun s hs => (hderiv s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  have hfB : ∀ᵐ t : ℝ, t ∈ Ioo α β →
      ‖deriv (fun s : ℝ => F (c + (s : ℂ) * v)) t‖ ≤ B t :=
    .of_forall fun t ht => by
      rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv, norm_mul]
      exact hB t (Ioo_subset_Icc_self ht)
  exact norm_sub_le_integral_of_norm_deriv_le_of_le hab hfc hfd hfB hBi

private theorem norm_primitive_sub_le_vertical (hder : ∀z∈upperHalfPlaneSet, HasDerivAt F (f z) z) {C R : ℝ} (hC : 0 < C)
    (hbd : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ C * ‖w‖ ^ S)
    (hS : S < -1) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (hzR : R ≤ ‖z‖)
    {T : ℝ} (hT : z.im ≤ T) :
    ‖F ((z.re : ℂ) + (T : ℂ) * Complex.I) -
        F z‖
      ≤ C * 2 ^ (-S) / (-(S + 1)) * ‖z‖ ^ (S + 1) := by
  have hzim : 0 < z.im := hz
  have hz0 : (0 : ℝ) < ‖z‖ := lt_of_lt_of_le hzim (le_trans (le_abs_self _) (abs_im_le_norm z))
  set β : ℝ := T - z.im with hβdef
  have hβ0 : 0 ≤ β := sub_nonneg.mpr hT
  set K : ℝ := C * 2 ^ (-S) with hKdef
  have hK : 0 < K := by positivity
  have hmem : ∀ s ∈ Icc (0 : ℝ) β, z + (s : ℂ) * Complex.I ∈ upperHalfPlaneSet := by
    intro s hs
    simp only [upperHalfPlaneSet, Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith [hs.1]
  have hB : ∀ s ∈ Icc (0 : ℝ) β, ‖Complex.I‖ *
      ‖f (z + (s : ℂ) * Complex.I)‖ ≤ K * (‖z‖ + s) ^ S := by
    intro s hs
    have hpos : (0 : ℝ) < (‖z‖ + s) / 2 := by linarith [hs.1]
    have h1 : ‖f (z + (s : ℂ) * Complex.I)‖
        ≤ C * ‖z + (s : ℂ) * Complex.I‖ ^ S :=
      hbd _ (hzR.trans (Complex.norm_le_norm_add_ofReal_mul_I z hzim.le hs.1))
    have h2 : ‖z + (s : ℂ) * Complex.I‖ ^ S ≤ ((‖z‖ + s) / 2) ^ S :=
      Real.rpow_le_rpow_of_nonpos hpos
        (Complex.norm_add_div_two_le_norm_add_ofReal_mul_I z hzim.le s) (by linarith)
    have h3 : ((‖z‖ + s) / 2) ^ S = 2 ^ (-S) * (‖z‖ + s) ^ S := by
      rw [Real.div_rpow (by linarith [hs.1]) (by norm_num), Real.rpow_neg (by norm_num)]
      field_simp
    rw [Complex.norm_I, one_mul, hKdef]
    calc ‖f (z + (s : ℂ) * Complex.I)‖
        ≤ C * ‖z + (s : ℂ) * Complex.I‖ ^ S := h1
      _ ≤ C * ((‖z‖ + s) / 2) ^ S := mul_le_mul_of_nonneg_left h2 hC.le
      _ = C * 2 ^ (-S) * (‖z‖ + s) ^ S := by rw [h3]; ring
  have hBi : IntervalIntegrable (fun s : ℝ => K * (‖z‖ + s) ^ S) volume 0 β := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hβ0]
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl ?_)
    have := hs.1
    linarith
  have hend : z + ((β : ℝ) : ℂ) * Complex.I = (z.re : ℂ) + (T : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hβdef] <;> ring
  have hstart : z + ((0 : ℝ) : ℂ) * Complex.I = z := by simp
  have hmain := norm_primitive_sub_le_integral hder hβ0 hmem hB hBi
  rw [hend, hstart] at hmain
  have hint := mul_le_mul_of_nonneg_left
    (TauCeti.integral_add_rpow_le_of_lt_neg_one (β := β) hz0 (by linarith : S < -1)) hK.le
  rw [← intervalIntegral.integral_const_mul] at hint
  refine hmain.trans (hint.trans (le_of_eq ?_))
  rw [hKdef]
  ring

/-- Crossing the upper half-plane along a horizontal segment at height `T` moves the
primitive by at most `C * T ^ (S)` times the length of the segment:
every point of the segment has norm at least `T`. -/
private theorem norm_primitive_sub_le_horizontal (hder : ∀z∈upperHalfPlaneSet, HasDerivAt F (f z) z) {C R : ℝ} (hC : 0 < C)
    (hbd : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ C * ‖w‖ ^ S)
    (hS : S < -1) {T : ℝ} (hT : 0 < T) (hTR : R ≤ T) (x y : ℝ) :
    ‖F ((y : ℂ) + (T : ℂ) * Complex.I) -
        F ((x : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ C * T ^ (S) * |y - x| := by
  set c : ℂ := (x : ℂ) + (T : ℂ) * Complex.I with hcdef
  set v : ℂ := ((y - x : ℝ) : ℂ) with hvdef
  have him : ∀ s : ℝ, (c + (s : ℂ) * v).im = T := by
    intro s
    simp [hcdef, hvdef]
  have hfar : ∀ s : ℝ, T ≤ ‖c + (s : ℂ) * v‖ := fun s =>
    (him s).ge.trans ((le_abs_self _).trans (abs_im_le_norm (c + (s : ℂ) * v)))
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, c + (s : ℂ) * v ∈ upperHalfPlaneSet := by
    intro s _
    simp only [upperHalfPlaneSet, Set.mem_ofPred_eq]
    rw [him s]
    exact hT
  have hB : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖v‖ * ‖f (c + (s : ℂ) * v)‖ ≤ |y - x| * (C * T ^ S) := by
    intro s _
    have hnv : ‖v‖ = |y - x| := by rw [hvdef, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖f (c + (s : ℂ) * v)‖
        ≤ C * ‖c + (s : ℂ) * v‖ ^ S := hbd _ (hTR.trans (hfar s))
    have h2 : ‖c + (s : ℂ) * v‖ ^ S ≤ T ^ S :=
      Real.rpow_le_rpow_of_nonpos hT (hfar s) (by linarith)
    rw [hnv]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC.le))
      (abs_nonneg _)
  have hBi : IntervalIntegrable (fun _ : ℝ => |y - x| * (C * T ^ S)) volume 0 1 :=
    intervalIntegrable_const
  have hend : c + ((1 : ℝ) : ℂ) * v = (y : ℂ) + (T : ℂ) * Complex.I := by
    rw [hcdef, hvdef]
    push_cast
    ring
  have hstart : c + ((0 : ℝ) : ℂ) * v = c := by simp
  have hmain := norm_primitive_sub_le_integral hder zero_le_one hmem hB hBi
  rw [hend, hstart] at hmain
  refine hmain.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ### The limit at infinity -/

/-- **The primitive converges at infinity** when the derivative exponent
is less than `-1`.  The estimate runs from `z` up a vertical ray, across at the height
`‖z‖ + ‖w‖`, and down to `w`. -/
theorem exists_tendsto_primitive_atInfinity_of_power_decay (hder : ∀z∈upperHalfPlaneSet, HasDerivAt F (f z) z)
    {C R : ℝ} (hC : 0<C) (hR : 0<R)
    (hbd : ∀w : ℂ, R≤‖w‖ → ‖f w‖≤C*‖w‖ ^ S)
    (hS : S < -1) :
    ∃ v : ℂ, Tendsto (F)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 v) := by
  have hS1 : S + 1 < 0 := by linarith
  set D : ℝ := C * 2 ^ (-S) / (-(S + 1))
  have hD : 0 < D := div_pos (by positivity) (by linarith)
  set M : ℝ := 2 * D + C with hMdef
  refine CompleteSpace.complete (f := map (F)
    (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet)) ?_
  rw [Metric.cauchy_iff]
  refine ⟨map_neBot, fun ε hε => ?_⟩
  obtain ⟨R', hR'R, hR'ε⟩ := Real.exists_le_mul_rpow_lt_of_neg (M := M) (p := S + 1) R hε hS1
  have hR'pos : 0 < R' := hR.trans_le hR'R
  refine ⟨F '' ({z : ℂ | R' ≤ ‖z‖} ∩ upperHalfPlaneSet), ?_, ?_⟩
  · refine mem_map.mpr (mem_of_superset ?_ (subset_preimage_image _ _))
    exact inter_mem (mem_inf_of_left (eventually_cobounded_le_norm R'))
      (mem_inf_of_right (mem_principal_self _))
  rintro - ⟨z, ⟨hzR', hzU⟩, rfl⟩ - ⟨w, ⟨hwR', hwU⟩, rfl⟩
  set T : ℝ := ‖z‖ + ‖w‖ with hTdef
  have hTR' : R' ≤ T := hzR'.trans (le_add_of_nonneg_right (norm_nonneg w))
  have hT0 : 0 < T := hR'pos.trans_le hTR'
  have hzT : z.im ≤ T := (Complex.im_le_norm z).trans (by linarith [norm_nonneg w])
  have hwT : w.im ≤ T := (Complex.im_le_norm w).trans (by linarith [norm_nonneg z])
  -- the three legs of the path
  have hleg1 := norm_primitive_sub_le_vertical hder hC hbd hS hzU
    (hR'R.trans hzR') hzT
  have hleg3 := norm_primitive_sub_le_vertical hder hC hbd hS hwU
    (hR'R.trans hwR') hwT
  have hleg2 := norm_primitive_sub_le_horizontal hder hC hbd hS hT0
    (hR'R.trans hTR') z.re w.re
  -- each leg is `O (R' ^ (S + 1))`
  have hdecay : ∀ r : ℝ, R' ≤ r → r ^ (S + 1) ≤ R' ^ (S + 1) :=
    fun r hr => Real.rpow_le_rpow_of_nonpos hR'pos hr hS1.le
  have hb1 := hleg1.trans (mul_le_mul_of_nonneg_left (hdecay _ hzR') hD.le)
  have hb3 := hleg3.trans (mul_le_mul_of_nonneg_left (hdecay _ hwR') hD.le)
  have hlen : |w.re - z.re| ≤ T :=
    (abs_sub _ _).trans (by rw [hTdef]; linarith [abs_re_le_norm z, abs_re_le_norm w])
  have hb2 := hleg2.trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_mul_le_rpow_add_one hR'pos hTR' hS1.le hlen) hC.le))
  calc dist (F z) (F w)
      ≤ D * R' ^ (S + 1) + C * R' ^ (S + 1) + D * R' ^ (S + 1) :=
        (dist_triangle4 _ (F ((z.re : ℂ) + (T : ℂ) * Complex.I))
          (F ((w.re : ℂ) + (T : ℂ) * Complex.I)) _).trans
          (by rw [dist_eq_norm', dist_eq_norm', dist_eq_norm]
              exact add_le_add (add_le_add hb1 hb2) hb3)
    _ = M * R' ^ (S + 1) := by rw [hMdef]; ring
    _ < ε := hR'ε


theorem exists_tendsto_primitive_atInfinity_of_upperHalfPlane_power_bound
    (hder : ∀z∈upperHalfPlaneSet, HasDerivAt F (f z) z)
    {C R : ℝ} (hC : 0<C) (hR : 0<R)
    (hbd : ∀w∈upperHalfPlaneSet, R≤‖w‖ → ‖f w‖≤C*‖w‖ ^ S)
    (hS : S < -1) :
    ∃v : ℂ, Tendsto F (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 v) := by
  classical
  let g : ℂ→ℂ := fun z=>if z∈upperHalfPlaneSet then f z else 0
  have hgder : ∀z∈upperHalfPlaneSet, HasDerivAt F (g z) z := by
    intro z hz
    simpa only [g,ite_eq_left hz] using hder z hz
  apply exists_tendsto_primitive_atInfinity_of_power_decay hgder hC hR ?_ hS
  intro w hw
  by_cases hwH : w∈upperHalfPlaneSet
  · simpa only [g,ite_eq_left hwH] using hbd w hwH hw
  · simp only [g,ite_eq_right hwH,norm_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)

#print axioms norm_primitive_sub_le_integral
#print axioms exists_tendsto_primitive_atInfinity_of_power_decay
#print axioms exists_tendsto_primitive_atInfinity_of_upperHalfPlane_power_bound

end Cantor.InverseSpectral
