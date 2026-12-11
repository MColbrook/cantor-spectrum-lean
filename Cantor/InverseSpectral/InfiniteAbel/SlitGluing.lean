module

public import TauCeti.Analysis.Complex.Conformal.Removability.Basic
public import Mathlib.Topology.ExtendFrom

/-! # Constructed analytic gluing from matching full slit limits

The continuous extension is constructed from the dense nonreal locus,
not supplied as a premise. Canonical Painleve removability then proves
actual holomorphy. Limits here are full one-sided half-plane limits,
not merely nontangential limits or equal almost-everywhere traces.

Reused canonical proofs: Mathlib `continuousOn_extendFrom` (Massot,
Dedecker) and Tau Ceti's real-axis removability theorem; exact pinned
versions and the actual checking command are recorded with the project.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Set TauCeti
open scoped Topology

theorem mem_closure_open_nonreal {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z∈U) :
    z∈closure (U∩{w : ℂ|w.im≠0}) := by
  by_cases hzi : z.im=0
  · have ht : Tendsto (fun y : ℝ=>z+(y : ℂ)*I) (𝓝[>] 0) (𝓝 z) := by
      simpa only [ofReal_zero,zero_mul,add_zero] using
        (((Complex.continuous_ofReal.tendsto 0).mul_const I).const_add z).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [ht.eventually (hU.mem_nhds hz),self_mem_nhdsWithin] with y hy hY
    refine ⟨hy,?_⟩
    change (z+(y : ℂ)*I).im≠0
    simpa only [add_im,hzi,mul_I_im,ofReal_re,zero_add] using (ne_of_gt hY)
  · exact subset_closure ⟨hz,hzi⟩

theorem exists_analytic_slit_gluing {U : Set ℂ} (hU : IsOpen U) {f : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f (U∩{z : ℂ|z.im≠0}))
    (hboundary : ∀r : ℝ,(r : ℂ)∈U → ∃a : ℂ,
      Tendsto f (𝓝[{z : ℂ|0<z.im}] (r : ℂ)) (𝓝 a) ∧
      Tendsto f (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 a)) :
    ∃F : ℂ→ℂ,AnalyticOnNhd ℂ F U ∧ EqOn F f (U∩{z : ℂ|z.im≠0}) ∧
      ∀z∈U,ContinuousAt f z → F z=f z := by
  let S : Set ℂ := U∩{z : ℂ|z.im≠0}
  have hS : IsOpen S := hU.inter (isClosed_eq continuous_im continuous_const).isOpen_compl
  have hclosure : U⊆closure S := fun z hz=>mem_closure_open_nonreal hU hz
  have hlim : ∀z∈U,∃a : ℂ,Tendsto f (𝓝[S] z) (𝓝 a) := by
    intro z hz
    by_cases hzi : z.im=0
    · have heq : z=(z.re : ℂ) := by
        apply Complex.ext <;> simp only [ofReal_re,ofReal_im,hzi]
      obtain ⟨a,hplus,hminus⟩ := hboundary z.re (heq ▸ hz)
      have hN := hplus.sup hminus
      rw [←nhdsWithin_union] at hN
      have hsets : {w : ℂ|0<w.im}∪{w : ℂ|w.im<0}={w : ℂ|w.im≠0} := by
        ext w
        simp only [mem_union,mem_ofPred_eq,ne_iff_lt_or_gt]
        tauto
      rw [hsets,←heq] at hN
      exact ⟨a,hN.mono_left (nhdsWithin_mono _ inter_subset_right)⟩
    · exact ⟨f z,((hf z ⟨hz,hzi⟩).continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩
  let F : ℂ→ℂ := extendFrom S f
  have hFc : ContinuousOn F U := continuousOn_extendFrom hclosure hlim
  have heq : EqOn F f S := extendFrom_extends hf.continuousOn
  have hFd : DifferentiableOn ℂ F S := by
    apply hf.differentiableOn.congr
    intro z hz
    exact heq hz
  have hFU : DifferentiableOn ℂ F U :=
    differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hU hFc hFd
  refine ⟨F,hFU.analyticOnNhd hU,heq,?_⟩
  intro z hz hcont
  exact extendFrom_eq (hclosure hz) (hcont.tendsto.mono_left nhdsWithin_le_nhds)

#print axioms mem_closure_open_nonreal
#print axioms exists_analytic_slit_gluing

end Cantor.InverseSpectral.InfiniteAbel
