module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.BandExpansion

/-! # The genuine imaginary-axis inverse and negative source boundary

Multiplication by i turns the finite map into another Pick function,
because its original real part is positive in the upper half-plane.
Its negative real boundary is real. Proved boundary monotonicity and
the no-plateau theorem give injectivity there. Actual properness then
gives the genuine inverse limit at every point of the imaginary axis,
including the origin.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (G : FiniteGapData N)

theorem finiteExtension_negative_injOn :
    InjOn (fun x : ℝ => G.finiteQuasimomentumExtension (x:ℂ)) (Iic 0) := by
  let F : ℂ → ℂ := fun z => I*G.finiteQuasimomentumExtension z
  have hGc : ContinuousOn F {z : ℂ | 0 ≤ z.im} :=
    continuousOn_const.mul G.continuousOn_finiteQuasimomentumExtension
  have hGD : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hGd : DifferentiableOn ℂ F upperHalfPlaneSet := hGD.const_mul I
  have hpos : ∀ z ∈ upperHalfPlaneSet, 0 < (F z).im := by
    intro z hz
    simpa only [F,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] using
      (G.finiteQuasimomentumExtension_bijOn.mapsTo hz).1
  have hline (x : ℝ) (hx : x ≤ 0) : (F (x:ℂ)).im = 0 := by
    obtain ⟨r,hr,hval⟩ := G.finiteBoundary_negative_value hx
    simp only [F,G.finiteQuasimomentumExtension_ofReal,hval,Complex.mul_im,
      Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,mul_zero,mul_one,zero_sub,zero_add,neg_zero]
  have hmono : MonotoneOn (fun x : ℝ => (F (x:ℂ)).re) (Iic 0) := by
    intro x hx y hy hxy
    have hm := monotoneOn_real_boundary_of_pick hGc hGd (fun z hz => (hpos z hz).le)
      (a := x) (b := y) (fun t ht => hline t (ht.2.trans hy))
    exact hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
  have hstrict : StrictMonoOn (fun x : ℝ => (F (x:ℂ)).re) (Iic 0) := by
    intro x hx y hy hxy
    by_contra hn
    have heq : (F (x:ℂ)).re = (F (y:ℂ)).re :=
      le_antisymm (hmono hx hy hxy.le) (le_of_not_gt hn)
    let c : ℝ := (x+y)/2
    have hc : c ∈ Ioo x y := ⟨by dsimp [c];linarith,by dsimp [c];linarith⟩
    have hplateau : ∀ t ∈ Ioo x y, (F (t:ℂ)).re = (F (x:ℂ)).re := by
      intro t ht
      have htneg : t ≤ 0 := ht.2.le.trans hy
      have hl := hmono hx htneg ht.1.le
      have hh := hmono htneg hy ht.2.le
      change (F (x:ℂ)).re ≤ (F (t:ℂ)).re at hl
      change (F (t:ℂ)).re ≤ (F (y:ℂ)).re at hh
      rw [← heq] at hh
      exact le_antisymm hh hl
    exact boundary_plateau_excludes_imaginary_zero hGc hGd hpos hplateau hc
      (hline c (hc.2.le.trans hy))
  intro x hx y hy heq
  apply hstrict.injOn hx hy
  exact congrArg (fun z : ℂ => (I*z).re) heq

theorem exists_imaginary_inverse_boundary {t : ℝ} (ht : 0 ≤ t) :
    ∃ q : ℝ, q ≤ 0 ∧ G.finiteQuasimomentumExtension (q:ℂ) = (t:ℂ)*I ∧
      Tendsto (invFunOn G.finiteQuasimomentumExtension upperHalfPlaneSet)
        (𝓝[G.finiteCombData.domain] ((t:ℂ)*I)) (𝓝 (q:ℂ)) := by
  obtain ⟨q,hq,hval⟩ := G.exists_negative_boundary_value ht
  have hqval : G.finiteQuasimomentumExtension (q:ℂ) = (t:ℂ)*I := by
    rwa [G.finiteQuasimomentumExtension_ofReal]
  have hFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  refine ⟨q,hq,hqval,G.finiteCombData.tendsto_inverse_of_unique_closed_fiber
    G.continuousOn_finiteQuasimomentumExtension G.finiteQuasimomentumExtension_bijOn
    G.tendsto_finiteExtension_cobounded_closed ?_⟩
  intro z hz hzval
  have hzi : z.im = 0 := by
    by_contra hn
    have hpos : 0 < z.im := lt_of_le_of_ne hz (Ne.symm hn)
    have h := (G.finiteQuasimomentumExtension_bijOn.mapsTo hpos).1
    rw [hzval,Complex.mul_I_re,Complex.ofReal_im,neg_zero] at h
    exact lt_irrefl _ h
  have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hzi])
  have hre : z.re ≤ 0 := by
    by_contra hn
    have h := (G.finiteCombData.real_boundary_axes G.continuousOn_finiteQuasimomentumExtension hFd
      G.finiteQuasimomentumExtension_bijOn G.finiteQuasimomentumExtension_zero
      G.tendsto_finiteExtension_cobounded_closed).2 z.re (lt_of_not_ge hn)
    rw [← heq,hzval,Complex.mul_I_re,Complex.ofReal_im,neg_zero] at h
    exact lt_irrefl _ h
  have hpre : G.finiteQuasimomentumExtension (z.re:ℂ) = G.finiteQuasimomentumExtension (q:ℂ) := by
    rw [← heq,hzval,hqval]
  have hrq := G.finiteExtension_negative_injOn hre hq hpre
  rw [heq,hrq]

theorem tendsto_inverse_comb_origin :
    Tendsto (invFunOn G.finiteQuasimomentumExtension upperHalfPlaneSet)
      (𝓝[G.finiteCombData.domain] (0:ℂ)) (𝓝 0) := by
  obtain ⟨q,hq,hval,hlim⟩ := G.exists_imaginary_inverse_boundary (t := 0) le_rfl
  have hval0 : G.finiteQuasimomentumExtension (q:ℂ) = 0 := by simpa using hval
  have hqzero : q = 0 := G.finiteExtension_negative_injOn hq le_rfl
    (hval0.trans G.finiteQuasimomentumExtension_zero.symm)
  simpa only [hqzero,Complex.ofReal_zero,zero_mul] using hlim

#print axioms finiteExtension_negative_injOn
#print axioms exists_imaginary_inverse_boundary
#print axioms tendsto_inverse_comb_origin

end Cantor.InverseSpectral.Realization.FiniteGapData
