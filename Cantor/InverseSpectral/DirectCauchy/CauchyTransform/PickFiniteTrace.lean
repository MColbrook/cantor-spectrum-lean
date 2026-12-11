module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Uniqueness

/-! # Finite complex non-tangential traces of genuine Pick functions

For a strict Pick function F, the actual reciprocal (F+i)^(-1) is bounded,
holomorphic and nonzero. Canonical Tau Ceti bounded-holomorphic Fatou and
boundary uniqueness give a finite nonzero reciprocal trace almost everywhere.
Inverting that trace gives the actual finite complex trace of F. No density,
absolute continuity or Hardy-p premise on F is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology

def pickBoundedReciprocal (F : ℂ → ℂ) (z : ℂ) : ℂ := (F z+I)⁻¹

theorem pick_add_I_ne_zero {v : ℂ} (hv : 0<v.im) : v+I≠0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [add_im,I_im,zero_im] at hi
  linarith

theorem norm_pickBoundedReciprocal_le {F : ℂ → ℂ}
    (hIm : ∀z∈upperHalfPlaneSet,0<(F z).im) {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    ‖pickBoundedReciprocal F z‖≤1 := by
  have hn : 1≤‖F z+I‖ := by
    have h := Complex.abs_im_le_norm (F z+I)
    rw [add_im,I_im,abs_of_pos (by linarith [hIm z hz])] at h
    linarith [hIm z hz]
  rw [pickBoundedReciprocal,norm_inv]
  exact inv_le_one_of_one_le₀ hn

theorem differentiableOn_pickBoundedReciprocal {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hIm : ∀z∈upperHalfPlaneSet,0<(F z).im) :
    DifferentiableOn ℂ (pickBoundedReciprocal F) upperHalfPlaneSet :=
  (hF.add_const I).inv (fun z hz => pick_add_I_ne_zero (hIm z hz))

theorem ae_exists_finite_nontangential_trace_of_pick {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hIm : ∀z∈upperHalfPlaneSet,0<(F z).im) :
    ∃f : ℝ → ℂ,AEStronglyMeasurable f volume ∧
      ∀ᵐx : ℝ,∀α : ℝ,Tendsto F (nontangentialFilter α x) (𝓝 (f x)) := by
  have hR := differentiableOn_pickBoundedReciprocal hF hIm
  have hbound : ∀z∈upperHalfPlaneSet,‖pickBoundedReciprocal F z‖≤1 :=
    fun z hz => norm_pickBoundedReciprocal_le hIm hz
  have hnonzero : ∀ᵐx : ℝ,upperHalfPlaneBoundaryFun (pickBoundedReciprocal F) x≠0 :=
    ae_upperHalfPlaneBoundaryFun_ne_zero hR hbound
      ⟨I,by change 0<(I:ℂ).im;norm_num,inv_ne_zero
        (pick_add_I_ne_zero (hIm I (by change 0<(I:ℂ).im;norm_num)))⟩
  refine ⟨fun x => (upperHalfPlaneBoundaryFun (pickBoundedReciprocal F) x)⁻¹-I,?_,?_⟩
  · have hm : AEStronglyMeasurable
        (fun x => (upperHalfPlaneBoundaryFun (pickBoundedReciprocal F) x)⁻¹) volume :=
      (aestronglyMeasurable_upperHalfPlaneBoundaryFun hR hbound).inv₀
    exact hm.sub aestronglyMeasurable_const
  · filter_upwards [hnonzero,ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hR hbound]
      with x hn ht
    intro α
    apply ((ht α).inv₀ hn |>.sub_const I).congr'
    have hc : nontangentialCone α ⊤ x∈nontangentialFilter α x := by
      rw [nontangentialFilter_def]
      exact self_mem_nhdsWithin
    filter_upwards [hc] with z hz
    simp only [pickBoundedReciprocal,inv_inv,add_sub_cancel_right]

#print axioms pick_add_I_ne_zero
#print axioms norm_pickBoundedReciprocal_le
#print axioms differentiableOn_pickBoundedReciprocal
#print axioms ae_exists_finite_nontangential_trace_of_pick

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
