module

public import Cantor.InverseSpectral.Comb.Symmetric.OriginSequence

/-! # The symmetric kernel limit gives the actual normalized spectral map

The genuine full symmetric image proves the positive-quadrant bijection.
Squaring transfers it to the spectral half-plane. The actual origin and
escaping sequences, together with the negative-ray coefficient, identify
this map with the known closed comb map. There is no unknown boundary
extension, inverse-origin premise, or whole-angle asymptotic premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators ComplexConjugate

theorem spectralPullback_bijOn_of_symmetric {J : Type*} (Q : Comb.Data J)
    {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n)) {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hbij : BijOn F upperHalfPlaneSet Q.symmetricDomain)
    (haxis : ∀y : ℝ,0<y → (F ((y:ℂ)*I)).re=0) :
    BijOn (F ∘ spectralPrincipalRoot) upperHalfPlaneSet Q.domain := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hr := spectralPrincipalRoot_re_im_pos hz
    have hpos := pick_limit_re_pos_of_quadrant D hconv hbij.injOn hr.1 hr.2
    exact (Q.symmetricDomain_positive_iff hpos).mp (hbij.mapsTo hr.2)
  · intro x hx y hy heq
    have he := hbij.injOn (spectralPrincipalRoot_re_im_pos hx).2
      (spectralPrincipalRoot_re_im_pos hy).2 heq
    have hpow := congrArg (fun z : ℂ => z^2) he
    have hx0 : x≠0 := by
      intro h
      have hp : 0<x.im := hx
      rw [h,Complex.zero_im] at hp
      exact lt_irrefl _ hp
    have hy0 : y≠0 := by
      intro h
      have hp : 0<y.im := hy
      rw [h,Complex.zero_im] at hp
      exact lt_irrefl _ hp
    simpa only [spectralPrincipalRoot_sq hx0,spectralPrincipalRoot_sq hy0] using hpow
  · intro z hz
    obtain ⟨w,hw,hval⟩ := hbij.surjOn ((Q.symmetricDomain_positive_iff hz.1).mpr hz)
    have hwr : 0 < w.re := by
      rcases lt_trichotomy w.re 0 with hr | hr | hr
      · have h := pick_limit_re_neg_of_quadrant D hconv hbij.injOn hr hw
        rw [hval] at h
        exact False.elim (h.not_ge hz.1.le)
      · have heq : w=(w.im:ℂ)*I := by apply Complex.ext <;> simp [hr]
        have h := haxis w.im hw
        rw [←heq,hval] at h
        exact False.elim (hz.1.ne' h)
      · exact hr
    have hsq : w^2∈upperHalfPlaneSet := by
      change 0<(w^2).im
      simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hwr hw) (mul_pos hw hwr)
    refine ⟨w^2,hsq,?_⟩
    simpa only [Function.comp_apply,spectralPrincipalRoot_sq_of_re_pos hwr] using hval

theorem inverse_origin_of_closed_comb_map {J : Type*} [Countable J] (Q : Comb.Data J)
    {A : ℂ → ℂ}
    (hAc : ContinuousOn A {z : ℂ|0≤z.im})
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet Q.domain) (hA0 : A 0=0)
    (hAp : Tendsto A (cobounded ℂ⊓𝓟 {z : ℂ|0≤z.im}) (cobounded ℂ)) :
    Tendsto (invFunOn A upperHalfPlaneSet) (𝓝[Q.domain] 0) (𝓝 0) := by
  apply Q.tendsto_inverse_of_unique_closed_fiber hAc hAb hAp
  intro z hz hval
  have hzi : z.im=0 := by
    by_contra hn
    have hp : 0<z.im := lt_of_le_of_ne hz (Ne.symm hn)
    have h := (hAb.mapsTo hp).1
    rw [hval,Complex.zero_re] at h
    exact lt_irrefl _ h
  have heq : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzi])
  have hreal : z.re=0 := Q.origin_fiber_subsingleton hAc hAd hAb hAp
    (by change A (z.re:ℂ)=0;simpa only [←heq] using hval)
    (by change A ((0:ℝ):ℂ)=0;simpa only [Complex.ofReal_zero] using hA0)
  rw [heq,hreal,Complex.ofReal_zero]

theorem symmetric_kernel_eq_actual_comb_map {J : Type*} [Countable J] (Q : Comb.Data J)
    {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n)) {F A : ℂ → ℂ} {G : ℝ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hbij : BijOn F upperHalfPlaneSet Q.symmetricDomain)
    (hIm : ∀w∈upperHalfPlaneSet,w.im≤(F w).im)
    (hbound : ∀w∈upperHalfPlaneSet,‖F w-w‖≤G/(2*w.im))
    (haxis : ∀y : ℝ,0<y → (F ((y:ℂ)*I)).re=0)
    (hAc : ContinuousOn A {z : ℂ|0≤z.im})
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet Q.domain) (hA0 : A 0=0)
    (hAp : Tendsto A (cobounded ℂ⊓𝓟 {z : ℂ|0≤z.im}) (cobounded ℂ))
    (hAn : Tendsto (fun y : ℝ => A ((-(y^2):ℝ):ℂ)/((y:ℂ)*I)) atTop (𝓝 1)) :
    EqOn (F ∘ spectralPrincipalRoot) A upperHalfPlaneSet := by
  have hP := spectralPullback_bijOn_of_symmetric Q D hconv hbij haxis
  have hPd : DifferentiableOn ℂ (F ∘ spectralPrincipalRoot) upperHalfPlaneSet :=
    hFd.comp differentiableOn_spectralPrincipalRoot (fun z hz => (spectralPrincipalRoot_re_im_pos hz).2)
  obtain ⟨a,haH,ha,hAa⟩ := exists_symmetric_limit_interior_origin_sequence Q D hFd hconv hbij hIm haxis
  exact Q.negative_normalized_eqOn_of_forward_end_sequences hPd hP hAc hAd hAb hA0
    (inverse_origin_of_closed_comb_map Q hAc hAd hAb hA0 hAp) haH ha hAa
    spectralEscapePoint_mem spectralEscapePoint_cobounded (spectralPullback_interior_escape hbound)
    (fun y hy => spectralPullback_negative_upper_limit hFd hy)
    (tendsto_infinitePickLift_div_imaginary hbound) hAn

#print axioms spectralPullback_bijOn_of_symmetric
#print axioms inverse_origin_of_closed_comb_map
#print axioms symmetric_kernel_eq_actual_comb_map

end Cantor.InverseSpectral.Comb
