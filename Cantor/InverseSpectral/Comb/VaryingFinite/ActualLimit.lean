module

public import Cantor.InverseSpectral.Comb.VaryingFinite.Surjectivity
public import Cantor.InverseSpectral.Realization.InfinitePickLimit
public import Cantor.InverseSpectral.Realization.Boundary.ClosedPickExtension

/-! # Constructed conformal limits of actual varying finite spectra

A uniform actual physical gap budget constructs the normal limit of
the actual Pick lifts. Its quantitative identity estimate prevents
collapse. Moving-slit Hurwitz and constructed local inverse limits prove
that the actual spectral limit maps onto the prescribed limiting comb.
Boundary prevertex convergence and zero normalization remain subsequent
obligations; neither is assumed here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

theorem spectralPullback_nonconstant_of_pick_bound {F : ℂ → ℂ} {G : ℝ}
    (hbound : ∀ w ∈ upperHalfPlaneSet, ‖F w-w‖ ≤ G/(2*w.im)) :
    ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, (F ∘ spectralPrincipalRoot) z = v := by
  intro v hv
  let x : ℝ := ‖v‖+|G|+1
  let w : ℂ := (x:ℂ)+I
  have hx : 0 < x := by dsimp only [x]; positivity
  have hwr : 0 < w.re := by simpa [w] using hx
  have hwi : 0 < w.im := by simp [w]
  have hsq : w^2 ∈ upperHalfPlaneSet := by
    change 0 < (w^2).im
    simpa only [pow_two,Complex.mul_im] using
      add_pos (mul_pos hwr hwi) (mul_pos hwi hwr)
  have hval : F w = v := by
    simpa only [Function.comp_apply,spectralPrincipalRoot_sq_of_re_pos hwr] using hv (w^2) hsq
  have hsmall := hbound w hwi
  rw [hval] at hsmall
  have hnorm : ‖w‖ ≤ ‖v‖+G/2 := by
    have ht := norm_add_le (w-v) v
    rw [sub_add_cancel,norm_sub_rev] at ht
    have him : w.im = 1 := by simp [w]
    rw [him,mul_one] at hsmall
    linarith
  have hre : x ≤ ‖w‖ := by
    simpa only [w,Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero] using Complex.re_le_norm w
  dsimp only [x] at hre
  linarith [le_abs_self G,abs_nonneg G]

theorem exists_actual_varying_finite_comb_limit {N : ℕ}
    (D : ℕ → FiniteGapData N) (Q : Comb.Data (Fin N)) {G : ℝ}
    (hG : ∀ n, (∑ j : Fin N, ((D n).right j-(D n).left j)) ≤ G)
    (hposition : ∀ j, Tendsto (fun n => (D n).finiteSlitBase j) atTop (𝓝 (Q.position j)))
    (hheight : ∀ j, Tendsto (fun n => (D n).finiteSlitHeight j) atTop (𝓝 (Q.height j)))
    (hpositive : ∀ j, 0 < Q.height j) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
      DifferentiableOn ℂ F upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun n => (D (s n)).finitePickLift) F atTop upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentumExtension)
        (F ∘ spectralPrincipalRoot) atTop upperHalfPlaneSet ∧
      DifferentiableOn ℂ (F ∘ spectralPrincipalRoot) upperHalfPlaneSet ∧
      BijOn (F ∘ spectralPrincipalRoot) upperHalfPlaneSet Q.domain ∧
      (∀ w ∈ upperHalfPlaneSet, ‖F w-w‖ ≤ G/(2*w.im)) ∧
      (∀ w ∈ upperHalfPlaneSet, w.im ≤ (F w).im) ∧
      (∀ y : ℝ, 0 < y → (F ((y:ℂ)*I)).re = 0) := by
  obtain ⟨s,F,hs,hFd,hconv,hIm,hbound,haxis⟩ :=
    exists_actual_infinitePickLift_limit D hG
  have hAd : DifferentiableOn ℂ (F ∘ spectralPrincipalRoot) upperHalfPlaneSet :=
    hFd.comp differentiableOn_spectralPrincipalRoot
      (fun z hz => (spectralPrincipalRoot_re_im_pos hz).2)
  have hAconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentumExtension)
      (F ∘ spectralPrincipalRoot) atTop upperHalfPlaneSet := by
    apply (hconv.comp spectralPrincipalRoot (fun z hz => (spectralPrincipalRoot_re_im_pos hz).2)
      differentiableOn_spectralPrincipalRoot.continuousOn).congr
    intro n z hz
    simp only [Function.comp_apply]
    rw [finitePickLift_spectralPrincipalRoot (D (s n)) hz,
      (D (s n)).finiteQuasimomentumExtension_eq hz]
  have hnc := spectralPullback_nonconstant_of_pick_bound hbound
  have hfinite (n : ℕ) : DifferentiableOn ℂ (D (s n)).finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => ((D (s n)).hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hinj : InjOn (F ∘ spectralPrincipalRoot) upperHalfPlaneSet :=
    (hurwitz_injOn isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected
      (Eventually.of_forall hfinite) hAconv (Eventually.of_forall
        (fun n => (D (s n)).finiteQuasimomentumExtension_bijOn.injOn)).frequently).resolve_right (by
          rintro ⟨v,hv⟩
          exact hnc v hv)
  have hbij := bijOn_limit_finiteComb (fun n => (D (s n)).finiteCombData) Q hfinite
    (fun n => (D (s n)).finiteQuasimomentumExtension_bijOn) hAconv hAd hinj hnc
    (fun j => (hposition j).comp hs.tendsto_atTop)
    (fun j => (hheight j).comp hs.tendsto_atTop) hpositive
  exact ⟨s,F,hs,hFd,hconv,hAconv,hAd,hbij,hbound,hIm,haxis⟩

#print axioms spectralPullback_nonconstant_of_pick_bound
#print axioms exists_actual_varying_finite_comb_limit

end Cantor.InverseSpectral.Comb
