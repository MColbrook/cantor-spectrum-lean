module

public import Cantor.InverseSpectral.Comb.TransitionExpansion
public import TauCeti.Analysis.Complex.Conformal.Reflection.Line
public import Mathlib.Topology.ExtendFrom
import all Mathlib.Basic.Complex.Basic

/-! # Local real-band expansion without a globally continuous inverse

A holomorphic Pick map with genuine full upper-half-plane limits on an
open real interval has a real, monotone boundary function there.
Continuity of that boundary function at the two interval endpoints
extends the order to the closed interval. Applying this to `F - id`
gives band expansion when `Im F ≥ Im z`.

The proof reuses Mathlib's actual `extendFrom` continuity theorem,
Tau Ceti's proved affine Schwarz reflection principle, the proved
normal-derivative positivity argument, and Mathlib's mean-value order
theorem. No global closed-half-plane inverse or boundary injectivity
is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter Set TauCeti UpperHalfPlane
open scoped Topology ComplexConjugate

theorem continuousOn_local_upper_extension {F : ℂ → ℂ} {B : ℝ → ℝ} {a b : ℝ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hlim : ∀x∈Ioo a b,Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ))) :
    ContinuousOn (extendFrom upperHalfPlaneSet F)
      {z : ℂ | 0 ≤ z.im ∧ z.re ∈ Ioo a b} := by
  apply continuousOn_extendFrom
  · intro z hz
    rw [Complex.closure_setOfPred_lt_im]
    exact hz.1
  · intro z hz
    by_cases hpos : 0 < z.im
    · exact ⟨F z,(hFd.differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hpos)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    · have hzero : z.im = 0 := le_antisymm (not_lt.mp hpos) hz.1
      have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hzero])
      refine ⟨(B z.re:ℂ),?_⟩
      have h := hlim z.re hz.2
      rwa [← heq] at h

theorem monotoneOn_boundary_of_local_pick {F : ℂ → ℂ} {B : ℝ → ℝ} {a b : ℝ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hPick : ∀z∈upperHalfPlaneSet,0 ≤ (F z).im)
    (hBc : ContinuousOn B (Icc a b))
    (hlim : ∀x∈Ioo a b,Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ))) :
    MonotoneOn B (Icc a b) := by
  let E : ℂ → ℂ := extendFrom upperHalfPlaneSet F
  let U : Set ℂ := {z | z.re ∈ Ioo a b}
  have hU : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hEc := continuousOn_local_upper_extension hFd hlim
  have hEF : EqOn E F upperHalfPlaneSet := by
    intro z hz
    exact extendFrom_extends hFd.continuousOn z hz
  have hEB (x : ℝ) (hx : x ∈ Ioo a b) : E (x:ℂ) = (B x:ℂ) := by
    apply extendFrom_eq _ (hlim x hx)
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hEd : DifferentiableOn ℂ E upperHalfPlaneSet := hFd.congr hEF
  let G : ℂ → ℂ := lineSchwarzReflection 0 1 0 1 E
  have hGd : DifferentiableOn ℂ G U := by
    apply differentiableOn_lineSchwarzReflection_of_symmetric hU
    · intro z hz
      change (0+1*(starRingEnd ℂ) ((z-0)/1)).re ∈ Ioo a b
      simpa only [sub_zero,div_one,zero_add,one_mul,Complex.conj_re]
        using (show z.re ∈ Ioo a b from hz)
    · apply hEc.mono
      intro z hz
      have hzi : 0 ≤ ((z-0)/1).im := hz.2
      exact ⟨by simpa only [sub_zero,div_one] using hzi,hz.1⟩
    · apply hEd.mono
      intro z hz
      simpa only [sub_zero,div_one] using hz.2
    · intro z hz hzi
      have hzero : z.im = 0 := by simpa only [sub_zero,div_one] using hzi
      have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hzero])
      rw [heq,hEB z.re hz]
      simp only [sub_zero,div_one,Complex.ofReal_im]
  have hGE (z : ℂ) (hz : 0 ≤ z.im) : G z = E z := by
    exact lineSchwarzReflection_of_coord_im_nonneg E (by simp) (by simp)
      (by simpa only [sub_zero,div_one] using hz)
  have hGF (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : G z = F z :=
    (hGE z (le_of_lt (show 0 < z.im from hz))).trans (hEF hz)
  have hGB (x : ℝ) (hx : x ∈ Ioo a b) : G (x:ℂ) = (B x:ℂ) :=
    (hGE (x:ℂ) (by simp)).trans (hEB x hx)
  have hlocal (x : ℝ) (hx : x ∈ Ioo a b) :
      ∃d : ℝ,HasDerivAt B d x ∧ 0 ≤ d := by
    have hxU : (x:ℂ) ∈ U := by
      change (x:ℂ).re ∈ Ioo a b
      simpa only [Complex.ofReal_re] using hx
    have hd := (hGd.differentiableAt (hU.mem_nhds hxU)).hasDerivAt
    have hreal : (G (x:ℂ)).im = 0 := by rw [hGB x hx];simp
    have hpos : ∀z∈upperHalfPlaneSet,(0:ℝ)*z.im ≤ (G z).im := by
      intro z hz
      rw [zero_mul,hGF z hz]
      exact hPick z hz
    refine ⟨(deriv G (x:ℂ)).re,?_,boundary_deriv_re_ge_of_im_ge hd hreal hpos⟩
    apply hd.real_of_complex.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (hGB t ht)).symm
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hBc
  · intro x hx
    exact ((hlocal x (by simpa only [interior_Icc] using hx)).choose_spec.1).differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨d,hd,hpos⟩ := hlocal x (by simpa only [interior_Icc] using hx)
    rwa [hd.deriv]

theorem local_boundary_interval_expansion {F : ℂ → ℂ} {B : ℝ → ℝ} {a b : ℝ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hExpand : ∀z∈upperHalfPlaneSet,z.im ≤ (F z).im)
    (hBc : ContinuousOn B (Icc a b))
    (hlim : ∀x∈Ioo a b,Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ)))
    (hab : a ≤ b) : B a-a ≤ B b-b := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => F z-z) upperHalfPlaneSet :=
    hFd.sub differentiableOn_id
  have hp : ∀z∈upperHalfPlaneSet,0 ≤ (F z-z).im := by
    intro z hz
    exact sub_nonneg.mpr (hExpand z hz)
  have hl (x : ℝ) (hx : x ∈ Ioo a b) :
      Tendsto (fun z : ℂ => F z-z) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 ((B x-x:ℝ):ℂ)) := by
    have hi : Tendsto (fun z : ℂ => z) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (x:ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_sub] using (hlim x hx).sub hi
  have hm := monotoneOn_boundary_of_local_pick hd hp (hBc.sub continuousOn_id) hl
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

#print axioms continuousOn_local_upper_extension
#print axioms monotoneOn_boundary_of_local_pick
#print axioms local_boundary_interval_expansion

end Cantor.InverseSpectral.Comb
