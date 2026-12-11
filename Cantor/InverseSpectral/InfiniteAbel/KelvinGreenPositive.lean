module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenNormalization
public import Cantor.InverseSpectral.InfiniteAbel.ComplexGreenContinuation
public import TauCeti.Analysis.PDE.Harnack.Basic

/-! # Genuine strict positivity of the actual compact Green potential

Its coefficient-one logarithmic normalization makes the constructed
potential tend to infinity. Actual Harnack comparison propagates strict
positivity through each half-plane; a local ball meeting the upper
half-plane handles every remaining real point off the carrier.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem harmonic_pos_of_pos_on_preconnected {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u U) (h0 : ∀ z ∈ U, 0 ≤ u z)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (hpos : 0 < u x) : 0 < u y := by
  have hK : IsCompact ({x, y} : Set ℂ) := (isCompact_singleton : IsCompact ({y} : Set ℂ)).insert x
  have hsub : ({x, y} : Set ℂ) ⊆ U := by
    intro z hz
    rcases hz with rfl | hz
    · exact hx
    · exact hz ▸ hy
  obtain ⟨C, hC, hcomp⟩ := hK.harnack_inequality hU hconn hsub
  have hbound := hcomp u hu h0 x (by simp) y (by simp)
  by_contra hbad
  have hprod := mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_gt hbad)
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

theorem originalKelvinGreen_tendsto_atTop : Tendsto (originalKelvinGreen D) (cobounded ℂ) atTop := by
  let C := originalGreenRegularPart D (-1) (((-1 : ℝ) : ℂ))
  have hreg := originalKelvinGreen_logarithmic_normalization enum D labels ha hb hE hmin hU hk hk1 hden
  have hlog : Tendsto (fun w : ℂ => Real.log ‖w‖) (cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_order.mp hreg).1 (C-1) (by linarith),
    hlog.eventually_ge_atTop (b-C+1)] with w hw hlogw
  linarith

theorem originalKelvinGreen_pos {w : ℂ} (hw : w ∈ (realCarrier (compactSpectrum E))ᶜ) :
    0 < originalKelvinGreen D w := by
  have hG := harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden
  have h0 := originalKelvinGreen_nonneg enum D labels ha hb hE hmin hU hk hk1 hden
  have hinfty := originalKelvinGreen_tendsto_atTop enum D labels ha hb hE hmin hU hk hk1 hden
  obtain ⟨B, _, hlarge⟩ := hasBasis_cobounded_norm.mem_iff.mp (hinfty.eventually_gt_atTop 0)
  let T : ℝ := |B|+1
  have hT : 0 < T := by dsimp only [T]; positivity
  have hBT : B ≤ T := by dsimp only [T]; linarith [le_abs_self B]
  have hupperSub : upperHalfPlaneSet ⊆ (realCarrier (compactSpectrum E))ᶜ :=
    fun z hz h => (ne_of_gt hz) h.1
  have hlowerSub : {z : ℂ | z.im < 0} ⊆ (realCarrier (compactSpectrum E))ᶜ :=
    fun z hz h => (ne_of_lt hz) h.1
  have hupper : ∀ z ∈ upperHalfPlaneSet, 0 < originalKelvinGreen D z := by
    have htU : (T : ℂ)*I ∈ upperHalfPlaneSet := by simpa using hT
    have hn : ‖(T : ℂ)*I‖ = T := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hT]
    have hbig : (T : ℂ)*I ∈ {x : ℂ | B ≤ ‖x‖} := by
      change B ≤ ‖(T : ℂ)*I‖
      rw [hn]
      exact hBT
    exact fun z hz => harmonic_pos_of_pos_on_preconnected isOpen_upperHalfPlaneSet
      (convex_halfSpace_im_gt 0).isPreconnected (hG.mono hupperSub) (fun v _ => h0 v)
      htU hz (hlarge hbig)
  have hlower : ∀ z : ℂ, z.im < 0 → 0 < originalKelvinGreen D z := by
    have htL : ((-T : ℝ) : ℂ)*I ∈ {z : ℂ | z.im < 0} := by simpa using neg_neg_of_pos hT
    have hn : ‖((-T : ℝ) : ℂ)*I‖ = T := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hT]
    have hbig : ((-T : ℝ) : ℂ)*I ∈ {x : ℂ | B ≤ ‖x‖} := by
      change B ≤ ‖((-T : ℝ) : ℂ)*I‖
      rw [hn]
      exact hBT
    exact fun z hz => harmonic_pos_of_pos_on_preconnected
      (isOpen_lt Complex.continuous_im continuous_const) (convex_halfSpace_im_lt 0).isPreconnected
      (hG.mono hlowerSub) (fun v _ => h0 v) htL hz (hlarge hbig)
  by_cases hu : 0 < w.im
  · exact hupper w hu
  by_cases hl : w.im < 0
  · exact hlower w hl
  have him : w.im = 0 := by linarith
  have hΩ : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ w hw
  have hwr : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
  obtain ⟨v, hv, hvU⟩ := upper_half_ball_nonempty w.re hr
  have hvb : v ∈ ball w r := by simpa only [← hwr] using hv
  exact harmonic_pos_of_pos_on_preconnected isOpen_ball (convex_ball w r).isPreconnected
    (hG.mono hball) (fun v _ => h0 v) hvb (mem_ball_self hr) (hupper v hvU)

#print axioms harmonic_pos_of_pos_on_preconnected
#print axioms originalKelvinGreen_tendsto_atTop
#print axioms originalKelvinGreen_pos

end Cantor.InverseSpectral.InfiniteAbel
