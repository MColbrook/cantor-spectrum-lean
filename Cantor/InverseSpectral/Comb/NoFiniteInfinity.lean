module

public import Cantor.InverseSpectral.Comb.BoundaryExtension
public import Cantor.InverseSpectral.Comb.InfinityApproach

/-! # Infinity has no finite prevertex in the actual comb boundary extension

Only the distinguished infinity fiber is proved unique. Boundary
injectivity at slit sides is neither assumed nor asserted. The disk
transport follows TauCeti's upper-half-plane boundary-fiber proof and
applies its proved pointwise Caratheodory inverse-cluster theorem.

Reuse: TauCeti.Analysis.Complex.Conformal.UpperHalfPlane.LocallyConnectedBoundary,
canonical Tau Ceti contributors, Apache-2.0.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators OnePoint

theorem real_ne_limit_of_single_approach {g : ℂ→ℂ} {p : ℂ}
    (hgc : ContinuousOn g {z | 0≤z.im}) (hgd : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hgi : InjOn g upperHalfPlaneSet)
    (hlim : Tendsto g (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (𝓝 p))
    (hloc : IsPreconnectedApproachAt (g '' upperHalfPlaneSet) p) (x : ℝ) : g x≠p := by
  let κ : ℂ→ℂ := fun w=>I*(1+w)/(1-w)
  have hκK : BijOn κ (closedBall 0 1\{1}) {z | 0≤z.im} :=
    bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff
  have hκH : BijOn κ (ball 0 1) upperHalfPlaneSet := bijOn_I_mul_one_add_div_one_sub_ball
  have hκc {w : ℂ} (hw : w≠1) : ContinuousAt κ w :=
    (hasDerivAt_I_mul_one_add_div_one_sub hw).continuousAt
  have hball1 {w : ℂ} (hw : w∈ball (0:ℂ) 1) : w≠1 := ne_of_mem_of_not_mem hw (by simp)
  let G := update (g∘κ) 1 p
  have hGc : ContinuousOn G (closedBall 0 1) := by
    refine continuousOn_update_iff.mpr ⟨fun w hw=>?_,fun _=>?_⟩
    · exact (hgc _ (hκK.mapsTo hw)).comp (hκc hw.2).continuousWithinAt hκK.mapsTo
    · exact hlim.comp tendsto_I_mul_one_add_div_one_sub_nhdsWithin_closedBall_sdiff_one
  have hfd : DifferentiableOn ℂ (g∘κ) (ball 0 1) :=
    hgd.comp (fun w hw=>(hasDerivAt_I_mul_one_add_div_one_sub (hball1 hw)).differentiableAt.differentiableWithinAt)
      hκH.mapsTo
  have hsub := subsingleton_sphere_fiber_of_isPreconnectedApproachAt hfd
    (hgi.comp hκH.injOn hκH.mapsTo) hGc (fun w hw=>update_of_ne (hball1 hw) _ _)
    (by simpa only [image_comp,hκH.image_eq] using hloc)
  intro hxp
  let ζ := ((x:ℂ)-I)/((x:ℂ)+I)
  have hζnorm : ‖ζ‖=1 := by
    simpa only [ζ,norm_div] using norm_sub_I_div_norm_add_I_ofReal x
  have hζK : ζ∈closedBall (0:ℂ) 1\{1} := bijOn_sub_I_div_add_I_im_nonneg.mapsTo (by simp)
  have hζ : ζ∈{w | w∈sphere (0:ℂ) 1 ∧ G w=p} := by
    refine ⟨mem_sphere_zero_iff_norm.mpr hζnorm,?_⟩
    rw [show G ζ=(g∘κ) ζ from update_of_ne hζK.2 _ _,comp_apply]
    exact (congrArg g (I_mul_one_add_sub_I_div_add_I_div_one_sub
      (add_I_ne_zero_of_im_nonneg (by simp)))).trans hxp
  have hOne : (1:ℂ)∈{w | w∈sphere (0:ℂ) 1 ∧ G w=p} := by simp [G]
  have heq : ζ=1 := hsub hζ hOne
  exact hζK.2 heq

namespace Data

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem inverted_coordinate_ne_zero_closed {f g : ℂ→ℂ}
    (hgc : ContinuousOn g {z | 0≤z.im}) (hgd : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hfU : BijOn f upperHalfPlaneSet D.domain)
    (hgf : EqOn g (fun z=>(f z-exteriorPoint)⁻¹) upperHalfPlaneSet)
    (hgne : ∀z∈upperHalfPlaneSet,g z≠0)
    (hlim : Tendsto g (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (𝓝 0)) :
    ∀z : ℂ,0≤z.im→g z≠0 := by
  have hgi : InjOn g upperHalfPlaneSet := by
    intro z hz w hw heq
    rw [hgf hz,hgf hw,inv_inj,sub_left_inj] at heq
    exact hfU.injOn hz hw heq
  have himage : g '' upperHalfPlaneSet=D.invertedDomain := by
    rw [hgf.image_eq,invertedDomain,←hfU.image_eq,image_image]
  have hloc : IsPreconnectedApproachAt (g '' upperHalfPlaneSet) 0 := by
    rw [himage]
    exact D.isPreconnectedApproachAt_inverted_zero
  have hreal := real_ne_limit_of_single_approach hgc hgd hgi hlim hloc
  intro z hz
  by_cases hzi : z.im=0
  · have heq : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hzi.symm)
    rw [←heq]
    exact hreal z.re
  · exact hgne z (lt_of_le_of_ne hz (Ne.symm hzi))

#print axioms inverted_coordinate_ne_zero_closed

end Data

#print axioms real_ne_limit_of_single_approach

end Cantor.InverseSpectral.Comb
