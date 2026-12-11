module

public import Cantor.InverseSpectral.Comb.Symmetric.Connected
public import Cantor.InverseSpectral.Comb.CorrectedTransition.NegativeInverse
public import Cantor.InverseSpectral.Realization.Boundary.PickReflection
public import Cantor.InverseSpectral.Realization.Boundary.ClosedPickExtension
public import Cantor.InverseSpectral.Realization.InfinitePickLimit

/-! # The actual finite Pick lift maps onto the full symmetric slit domain

The two open quadrants use the genuine finite spectral bijection and its
proved Schwarz reflection. The intervening imaginary axis is covered by
the actual negative real boundary. Its injectivity is already proved by
Pick boundary order and the exclusion of a boundary plateau.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

variable {N : ℕ} (D : FiniteGapData N)

theorem finitePickLift_re_zero_of_re_zero {w : ℂ} (hw : w.re = 0) :
    (D.finitePickLift w).re = 0 := by
  rw [D.finitePickLift_of_re_nonneg hw.ge]
  exact D.finiteExtension_sq_re_zero hw

theorem finitePickLift_re_neg_of_re_neg {w : ℂ} (hw : w.re < 0) (hi : 0 < w.im) :
    (D.finitePickLift w).re < 0 := by
  have hr : 0 < (-conj w).re := by simpa using hw
  have hh : 0 < (-conj w).im := by simpa using hi
  have h := D.finitePickLift_re_pos_of_quadrant hr hh
  rw [D.finitePickLift_reflection] at h
  simpa only [Complex.neg_re,Complex.conj_re,neg_pos] using h

theorem finitePickLift_mapsTo_symmetric :
    MapsTo D.finitePickLift upperHalfPlaneSet D.finiteCombData.symmetricDomain := by
  intro w hw
  rcases lt_trichotomy w.re 0 with hr | hr | hr
  · have hre : 0 < (-conj w).re := by simpa using hr
    have him : 0 < (-conj w).im := by simpa using hw
    have hsq : (-conj w)^2 ∈ upperHalfPlaneSet := by
      change 0 < ((-conj w)^2).im
      simpa only [pow_two,Complex.mul_im] using
        add_pos (mul_pos hre him) (mul_pos him hre)
    have hval := D.finiteQuasimomentumExtension_bijOn.mapsTo hsq
    have hmem : D.finitePickLift (-conj w) ∈ D.finiteCombData.domain := by
      rwa [D.finitePickLift_of_re_nonneg hre.le]
    have hfull := (D.finiteCombData.symmetricDomain_positive_iff hmem.1).mpr hmem
    have hback := D.finiteCombData.neg_conj_mem_symmetricDomain hfull
    simpa only [D.finitePickLift_reflection,map_neg,starRingEnd_self_apply,neg_neg] using hback
  · have hi : 0 < (D.finitePickLift w).im := hw.trans_le (D.finitePickLift_im_ge hw)
    have heq : D.finitePickLift w = ((D.finitePickLift w).im:ℂ)*I := by
      apply Complex.ext <;> simp [D.finitePickLift_re_zero_of_re_zero hr]
    rw [heq]
    exact D.finiteCombData.imaginary_mem_symmetricDomain hi
  · have hsq : w^2 ∈ upperHalfPlaneSet := by
      change 0 < (w^2).im
      simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hr hw) (mul_pos hw hr)
    have hval := D.finiteQuasimomentumExtension_bijOn.mapsTo hsq
    rw [←D.finitePickLift_of_re_nonneg hr.le] at hval
    exact (D.finiteCombData.symmetricDomain_positive_iff hval.1).mpr hval

theorem finitePickLift_injOn : InjOn D.finitePickLift upperHalfPlaneSet := by
  have hright : InjOn D.finitePickLift {w | 0 ≤ w.re ∧ 0 < w.im} := by
    intro x hx y hy heq
    have hs (z : ℂ) (hr : 0 < z.re) (hi : 0 < z.im) : z^2 ∈ upperHalfPlaneSet := by
      change 0 < (z^2).im
      simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hr hi) (mul_pos hi hr)
    by_cases hxr : x.re = 0
    · have hyr : y.re = 0 := by
        by_contra hn
        have hpos := D.finitePickLift_re_pos_of_quadrant (lt_of_le_of_ne hy.1 (Ne.symm hn)) hy.2
        rw [←heq,D.finitePickLift_re_zero_of_re_zero hxr] at hpos
        exact lt_irrefl _ hpos
      have hxs : x^2 = ((-(x.im^2):ℝ):ℂ) := by
        apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hxr]
      have hys : y^2 = ((-(y.im^2):ℝ):ℂ) := by
        apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hyr]
      rw [D.finitePickLift_of_re_nonneg hx.1,D.finitePickLift_of_re_nonneg hy.1,hxs,hys] at heq
      have hp := D.finiteExtension_negative_injOn (neg_nonpos.mpr (sq_nonneg x.im))
        (neg_nonpos.mpr (sq_nonneg y.im)) heq
      apply Complex.ext (hxr.trans hyr.symm)
      nlinarith [hx.2,hy.2]
    · have hxp : 0 < x.re := lt_of_le_of_ne hx.1 (Ne.symm hxr)
      have hyp : 0 < y.re := by
        by_contra hn
        have hyzero : y.re = 0 := le_antisymm (le_of_not_gt hn) hy.1
        have hpos := D.finitePickLift_re_pos_of_quadrant hxp hx.2
        rw [heq,D.finitePickLift_re_zero_of_re_zero hyzero] at hpos
        exact lt_irrefl _ hpos
      rw [D.finitePickLift_of_re_nonneg hx.1,D.finitePickLift_of_re_nonneg hy.1] at heq
      have hsquare := D.finiteQuasimomentumExtension_bijOn.injOn (hs x hxp hx.2) (hs y hyp hy.2) heq
      have hroot := congrArg spectralPrincipalRoot hsquare
      simpa only [spectralPrincipalRoot_sq_of_re_pos hxp,spectralPrincipalRoot_sq_of_re_pos hyp] using hroot
  intro x hx y hy heq
  by_cases hxr : 0 ≤ x.re
  · have hyr : 0 ≤ y.re := by
      by_contra hn
      have hnval := D.finitePickLift_re_neg_of_re_neg (lt_of_not_ge hn) hy
      have hxval : 0 ≤ (D.finitePickLift x).re := by
        rcases eq_or_lt_of_le hxr with he | hp
        · exact (D.finitePickLift_re_zero_of_re_zero he.symm).ge
        · exact (D.finitePickLift_re_pos_of_quadrant hp hx).le
      rw [heq] at hxval
      exact hnval.not_ge hxval
    exact hright ⟨hxr,hx⟩ ⟨hyr,hy⟩ heq
  · have hyr : y.re < 0 := by
      by_contra hn
      have hyval : 0 ≤ (D.finitePickLift y).re := by
        rcases eq_or_lt_of_le (le_of_not_gt hn) with he | hp
        · exact (D.finitePickLift_re_zero_of_re_zero he.symm).ge
        · exact (D.finitePickLift_re_pos_of_quadrant hp hy).le
      have hxval := D.finitePickLift_re_neg_of_re_neg (lt_of_not_ge hxr) hx
      rw [heq] at hxval
      exact hxval.not_ge hyval
    have hnegre : 0 ≤ (-conj x).re := by simpa using (le_of_not_ge hxr : x.re ≤ 0)
    have hyre : 0 ≤ (-conj y).re := by simpa using hyr.le
    have he := hright ⟨hnegre,by simpa using hx⟩ ⟨hyre,by simpa using hy⟩
      (by rw [D.finitePickLift_reflection,D.finitePickLift_reflection,heq])
    simpa using congrArg (fun z : ℂ => -conj z) he

theorem finitePickLift_surjOn_symmetric :
    SurjOn D.finitePickLift upperHalfPlaneSet D.finiteCombData.symmetricDomain := by
  have hright {z : ℂ} (hz : z ∈ D.finiteCombData.domain) :
      ∃ w ∈ upperHalfPlaneSet, 0 < w.re ∧ D.finitePickLift w = z := by
    obtain ⟨v,hv,hval⟩ := D.finiteQuasimomentumExtension_bijOn.surjOn hz
    refine ⟨spectralPrincipalRoot v,(spectralPrincipalRoot_re_im_pos hv).2,
      (spectralPrincipalRoot_re_im_pos hv).1,?_⟩
    rw [D.finitePickLift_of_re_nonneg (spectralPrincipalRoot_re_im_pos hv).1.le,
      spectralPrincipalRoot_sq (by intro h; simp [h] at hv)]
    exact hval
  intro z hz
  rcases lt_trichotomy z.re 0 with hr | hr | hr
  · have hmem := D.finiteCombData.neg_conj_mem_symmetricDomain hz
    have hpos : 0 < (-conj z).re := by simpa using hr
    obtain ⟨w,hw,hwr,hval⟩ := hright ((D.finiteCombData.symmetricDomain_positive_iff hpos).mp hmem)
    refine ⟨-conj w,by simpa using hw,?_⟩
    rw [D.finitePickLift_reflection,hval]
    simp
  · obtain ⟨q,hq,hval⟩ := D.exists_negative_boundary_value hz.1.le
    have hqp : 0 < -q := by
      have hqn : q ≠ 0 := by
        intro he
        rw [he,D.finiteQuasimomentumBoundary_zero] at hval
        have h := congrArg Complex.im hval
        simp only [Complex.zero_im,Complex.mul_I_im,Complex.ofReal_re] at h
        exact hz.1.ne' h.symm
      exact neg_pos.mpr (lt_of_le_of_ne hq hqn)
    let w : ℂ := (Real.sqrt (-q):ℂ)*I
    have hw : w ∈ upperHalfPlaneSet := by simpa [w] using Real.sqrt_pos.mpr hqp
    have hsq : w^2 = (q:ℂ) := by
      apply Complex.ext <;> simp [w,pow_two,Complex.mul_re,Complex.mul_im,Real.sq_sqrt hqp.le]
      nlinarith [Real.sq_sqrt hqp.le]
    refine ⟨w,hw,?_⟩
    rw [D.finitePickLift_of_re_nonneg (by simp [w]),hsq,D.finiteQuasimomentumExtension_ofReal,hval]
    apply Complex.ext <;> simp [hr]
  · obtain ⟨w,hw,hwr,hval⟩ := hright ((D.finiteCombData.symmetricDomain_positive_iff hr).mp hz)
    exact ⟨w,hw,hval⟩

theorem finitePickLift_bijOn_symmetric :
    BijOn D.finitePickLift upperHalfPlaneSet D.finiteCombData.symmetricDomain :=
  ⟨D.finitePickLift_mapsTo_symmetric,D.finitePickLift_injOn,D.finitePickLift_surjOn_symmetric⟩

#print axioms finitePickLift_re_zero_of_re_zero
#print axioms finitePickLift_re_neg_of_re_neg
#print axioms finitePickLift_mapsTo_symmetric
#print axioms finitePickLift_injOn
#print axioms finitePickLift_surjOn_symmetric
#print axioms finitePickLift_bijOn_symmetric

end Cantor.InverseSpectral.Realization.FiniteGapData
