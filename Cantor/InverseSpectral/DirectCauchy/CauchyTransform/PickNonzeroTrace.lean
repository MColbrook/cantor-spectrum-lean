module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.FiniteMeasureTrace
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Limit

/-! # The finite Cauchy boundary trace is genuinely nonzero almost everywhere

For a strict Pick function both F and -1/F are strict Pick. Their actual
finite non-tangential traces multiply to -1, so neither trace can vanish.
The measure corollary permits singular finite measures and uses no
positive-density or absolute-continuity premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem exists_nonzero_nontangential_trace_of_pick {F : ℂ→ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hIm : ∀z∈upperHalfPlaneSet,0<(F z).im) :
    ∃f : ℝ→ℂ,AEStronglyMeasurable f volume ∧
      ∀ᵐx : ℝ,f x≠0 ∧ ∀alpha : ℝ,Tendsto F (nontangentialFilter alpha x) (𝓝 (f x)) := by
  have hne (z : ℂ) (hz : z∈upperHalfPlaneSet) : F z≠0 := by
    intro heq
    have hp := hIm z hz
    rw [heq,zero_im] at hp
    exact lt_irrefl _ hp
  let G : ℂ→ℂ := fun z=> -(F z)⁻¹
  have hG : DifferentiableOn ℂ G upperHalfPlaneSet := (hF.inv hne).neg
  have hGim : ∀z∈upperHalfPlaneSet,0<(G z).im := by
    intro z hz
    dsimp only [G]
    simp only [neg_im,inv_im,neg_div,neg_neg]
    exact div_pos (hIm z hz) (Complex.normSq_pos.mpr (hne z hz))
  obtain ⟨f,hfm,hft⟩ := ae_exists_finite_nontangential_trace_of_pick hF hIm
  obtain ⟨g,hgm,hgt⟩ := ae_exists_finite_nontangential_trace_of_pick hG hGim
  refine ⟨f,hfm,?_⟩
  filter_upwards [hft,hgt] with x hfx hgx
  haveI := nontangentialFilter_neBot (by norm_num : (0 : ℝ)<1) x
  have hprod := (hfx 1).mul (hgx 1)
  have hc : nontangentialCone 1 ⊤ x∈nontangentialFilter 1 x := by
    rw [nontangentialFilter_def]
    exact self_mem_nhdsWithin
  have heq : (fun z=>F z*G z)=ᶠ[nontangentialFilter 1 x] fun _=>(-1 : ℂ) := by
    filter_upwards [hc] with z hz
    have hzH : z∈upperHalfPlaneSet := (mem_nontangentialCone.mp hz).1
    simp only [G,mul_neg,mul_inv_cancel₀ (hne z hzH)]
  have hfg : f x*g x=(-1 : ℂ) := tendsto_nhds_unique hprod (tendsto_const_nhds.congr' heq.symm)
  refine ⟨?_,hfx⟩
  intro hfzero
  rw [hfzero,zero_mul] at hfg
  exact (zero_ne_one : (0 : ℂ)≠1) (by simpa using congrArg Neg.neg hfg)

theorem exists_actual_finite_measure_cauchy_nonzero_trace (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hnu : nu≠0) :
    ∃f : ℝ→ℂ,AEStronglyMeasurable f volume ∧
      ∀ᵐx : ℝ,f x≠0 ∧ ∀alpha : ℝ,Tendsto (resolventTransform nu)
        (nontangentialFilter alpha x) (𝓝 (f x)) := by
  exact exists_nonzero_nontangential_trace_of_pick (differentiableOn_finite_measure_cauchy nu)
    (fun z hz=>im_resolventTransform_pos_of_upper hnu hz)

#print axioms exists_nonzero_nontangential_trace_of_pick
#print axioms exists_actual_finite_measure_cauchy_nonzero_trace

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
