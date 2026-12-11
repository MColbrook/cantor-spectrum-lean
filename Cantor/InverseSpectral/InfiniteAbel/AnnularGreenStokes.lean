module

public import Cantor.InverseSpectral.InfiniteAbel.CircleLaplacian
public import Cantor.InverseSpectral.InfiniteAbel.RadialGapSeparator
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-! # Actual Stokes flux through a gap annulus

The potential is harmonic only near the compact annulus. Canonical smooth
extension fills the inner hole; genuine distributional integration by
parts transfers the radial cutoff Laplacian to that extension. Its
Laplacian vanishes across the transition, so canonical disc Stokes gives
the actual contour integral. There is no supplied period/flux identity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open scoped Topology ContDiff Laplacian Distributions

theorem radial_cutoff_green_stokes {a b r : ℝ} (ha : 0<a) (hab : a<b)
    (har : a<r) (hrb : r<b) {u : ℂ → ℝ}
    (hu : ∀ z ∈ closedBall (0 : ℂ) b \ ball 0 a, HarmonicAt u z) :
    ∮ z in C(0,r), complexGreenDifferential u z =
      -I*((∫ z, u z*Δ (radialGapBump a b ha hab : ℂ → ℝ) z : ℝ) : ℂ) := by
  let A : Set ℂ := closedBall 0 b \ ball 0 a
  let chi : ℂ → ℝ := radialGapBump a b ha hab
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) b).diff isOpen_ball
  obtain ⟨v,hv,hvs,hvu⟩ := hAc.exists_contDiff_eventuallyEq 2 (fun z hz => (hu z hz).1)
  have hDelta : ∀ z∈A, Δ v z=0 := by
    intro z hz
    rw [(laplacian_congr_nhds (hvu z hz)).self_of_nhds]
    exact (hu z hz).2.self_of_nhds
  have hproduct : ∀ z, u z*Δ chi z = v z*Δ chi z := by
    intro z
    by_cases hz : z∈A
    · rw [(hvu z hz).self_of_nhds]
    · have hzero : Δ chi z=0 := radialGapBump_laplacian_zero_of_notmem_annulus ha hab hz
      rw [hzero,mul_zero,mul_zero]
  let phi : 𝓓(⊤,ℝ) := ⟨chi,(radialGapBump a b ha hab).contDiff,
    (radialGapBump a b ha hab).hasCompactSupport,subset_univ _⟩
  have hibp := hv.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) phi
  simp only [smul_eq_mul] at hibp
  change (∫ z, Δ chi z*v z) = ∫ z, chi z*Δ v z at hibp
  have hCut : ∀ z, chi z*Δ v z = (ball (0 : ℂ) r).indicator (Δ v) z := by
    intro z
    by_cases hz : z∈A
    · rw [hDelta z hz,mul_zero]
      by_cases hzr : z∈ball (0 : ℂ) r <;> simp [hzr,hDelta z hz]
    · have hnorm : ‖z‖<a ∨ b<‖z‖ := by
        by_cases hzb : ‖z‖≤b
        · exact Or.inl (by
            by_contra hn
            apply hz
            exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hzb,
              by simpa only [mem_ball,dist_zero_right] using hn⟩)
        · exact Or.inr (lt_of_not_ge hzb)
      rcases hnorm with hza | hbz
      · have hc : chi z=1 := (radialGapBump a b ha hab).one_of_mem_closedBall (by
          simpa only [mem_closedBall,dist_zero_right,radialGapBump] using hza.le)
        have hzr : z∈ball (0 : ℂ) r := by
          simpa only [mem_ball,dist_zero_right] using hza.trans har
        rw [hc,one_mul,indicator_of_mem hzr]
      · have hc : chi z=0 := (radialGapBump a b ha hab).zero_of_le_dist (by
          simpa only [dist_zero_right,radialGapBump] using hbz.le)
        have hzr : z∉ball (0 : ℂ) r := by
          simp only [mem_ball,dist_zero_right,not_lt]
          exact (hrb.trans hbz).le
        rw [hc,zero_mul,indicator_of_notMem hzr]
  have hIntegrals : (∫ z, u z*Δ chi z) = ∫ z in ball (0 : ℂ) r, Δ v z := by
    calc
      _ = ∫ z, v z*Δ chi z := integral_congr_ae (Eventually.of_forall hproduct)
      _ = ∫ z, chi z*Δ v z := by
        simpa only [mul_comm] using hibp
      _ = ∫ z, (ball (0 : ℂ) r).indicator (Δ v) z := integral_congr_ae (Eventually.of_forall hCut)
      _ = _ := integral_indicator measurableSet_ball
  have hCircle : (∮ z in C(0,r),complexGreenDifferential u z) =
      ∮ z in C(0,r),complexGreenDifferential v z := by
    apply circleIntegral.integral_congr (ha.trans har).le
    intro z hz
    have hzr : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
    have hzA : z∈A := ⟨by simpa only [mem_closedBall,dist_zero_right,hzr] using hrb.le,
      by simpa only [mem_ball,dist_zero_right,hzr,not_lt] using har.le⟩
    have heq : (fun w => (v w : ℂ))=ᶠ[𝓝 z] (fun w => (u w : ℂ)) :=
      (hvu z hzA).mono (fun w hw => congrArg Complex.ofReal hw)
    simp only [complexGreenDifferential,wirtingerDeriv_eq_complexLinearPart,heq.fderiv_eq]
  rw [hCircle,circleIntegral_complexGreenDifferential (ha.trans har).le (fun z _=>hv.contDiffAt)]
  rw [hIntegrals]
  congr 1
  have hint : IntegrableOn (Δ v) (ball (0 : ℂ) r) volume :=
    ((hv.continuous_laplacian.continuousOn).integrableOn_compact (μ := volume)
      (isCompact_closedBall (0 : ℂ) r)).mono_set ball_subset_closedBall
  exact Complex.ofRealCLM.integral_comp_comm hint

#print axioms radial_cutoff_green_stokes

end Cantor.InverseSpectral.InfiniteAbel
