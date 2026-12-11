module

public import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Proper conformal maps with an explicitly identified boundary image

The target is an ordinary open preconnected subset of the complex plane.
No complementary component or surjectivity is supplied. Properness at
infinity closes the image of the source closure; canonical Tau Ceti
boundary correspondence excludes interior/boundary collisions. Equality
of the actual frontiers and one common interior point determine the image.
The real boundary may double back, as it does along both sides of a slit.

The holomorphic open-map and boundary-disjointness proofs are reused from
Tau Ceti's `Conformal/BoundaryCorrespondence.lean` (Apache-2.0).
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Bornology Complex Filter Metric Set Topology

/-- Norm properness prevents a finite image limit from having escaping
preimages. Only continuity on the source closure is used. -/
theorem closure_image_eq_image_closure_of_norm_proper
    {F : ℂ→ℂ} {U : Set ℂ} (hFc : ContinuousOn F (closure U))
    (hproper : ∀ R : ℝ, ∃ S : ℝ, ∀ z∈closure U, S≤‖z‖ → R≤‖F z‖) :
    closure (F '' U)=F '' closure U := by
  refine Subset.antisymm (fun w hw=>?_) hFc.image_closure
  obtain ⟨S,hS⟩ := hproper (‖w‖+1)
  let K := closure U∩closedBall (0 : ℂ) S
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) S).inter_left isClosed_closure
  have hKI : IsClosed (F '' K) :=
    (hK.image_of_continuousOn (hFc.mono inter_subset_left)).isClosed
  have hlarge : IsClosed {v : ℂ | ‖w‖+1≤‖v‖} := isClosed_le continuous_const continuous_norm
  have hsub : F '' U⊆F '' K∪{v : ℂ | ‖w‖+1≤‖v‖} := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hzS : S≤‖z‖
    · exact Or.inr (hS z (subset_closure hz) hzS)
    · exact Or.inl ⟨z,⟨subset_closure hz,mem_closedBall_zero_iff.mpr (not_le.mp hzS).le⟩,rfl⟩
  have hw' := closure_mono hsub hw
  rw [(hKI.union hlarge).closure_eq] at hw'
  rcases hw' with ⟨z,hz,rfl⟩ | hw'
  · exact ⟨z,hz.1,rfl⟩
  · exact (not_le_of_gt (by linarith : ‖w‖<‖w‖+1) hw').elim

/-- Two open preconnected sets with the same actual frontier and one common
point coincide. No choice of a complementary component is assumed. -/
theorem eq_of_open_preconnected_of_frontier_eq
    {A B : Set ℂ} (hAo : IsOpen A) (hAc : IsPreconnected A)
    (hBo : IsOpen B) (hBc : IsPreconnected B)
    (hfrontier : frontier A=frontier B) (hmeet : (A∩B).Nonempty) : A=B := by
  refine Subset.antisymm
    (hAc.subset_of_closure_inter_subset hBo hmeet ?_)
    (hBc.subset_of_closure_inter_subset hAo (by simpa only [inter_comm] using hmeet) ?_)
  · intro w hw
    by_contra hwB
    have hwfr : w∈frontier B := hBo.frontier_eq ▸ ⟨hw.1,hwB⟩
    rw [← hfrontier,hAo.frontier_eq] at hwfr
    exact hwfr.2 hw.2
  · intro w hw
    by_contra hwA
    have hwfr : w∈frontier A := hAo.frontier_eq ▸ ⟨hw.1,hwA⟩
    rw [hfrontier,hBo.frontier_eq] at hwfr
    exact hwfr.2 hw.2

/-- Actual holomorphic injectivity, boundary values and properness determine
the entire image even for a non-Jordan target such as a slit comb. -/
theorem bijOn_of_proper_boundary_image
    {F : ℂ→ℂ} {U D : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hFd : DifferentiableOn ℂ F U) (hFi : InjOn F U)
    (hFc : ContinuousOn F (closure U))
    (hproper : ∀ R : ℝ, ∃ S : ℝ, ∀ z∈closure U, S≤‖z‖ → R≤‖F z‖)
    (hDo : IsOpen D) (hDc : IsPreconnected D)
    (hboundary : F '' frontier U=frontier D)
    (hmeet : (F '' U∩D).Nonempty) : BijOn F U D := by
  have hIo : IsOpen (F '' U) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo hFd hFi
  have hclosure := closure_image_eq_image_closure_of_norm_proper hFc hproper
  have hfrontier : frontier (F '' U)=F '' frontier U := by
    refine Subset.antisymm ?_
      (TauCeti.image_frontier_subset_frontier_image hUo hFd hFi hFc (fun _ _=>rfl))
    intro w hw
    rw [hIo.frontier_eq,hclosure] at hw
    obtain ⟨⟨z,hz,rfl⟩,hnot⟩ := hw
    exact ⟨z,hUo.frontier_eq ▸ ⟨hz,fun hzU=>hnot ⟨z,hzU,rfl⟩⟩,rfl⟩
  have himage : F '' U=D := eq_of_open_preconnected_of_frontier_eq hIo
    (hUc.image F hFd.continuousOn) hDo hDc (hfrontier.trans hboundary) hmeet
  exact ⟨fun z hz=>himage ▸ mem_image_of_mem F hz,hFi,fun w hw=>himage.symm ▸ hw⟩

/-- A continuous extension preserves properness at infinity. The source
need not have a Jordan boundary, and only interior properness is supplied. -/
theorem norm_proper_closure_of_norm_proper
    {F : ℂ→ℂ} {U : Set ℂ} (hFc : ContinuousOn F (closure U))
    (hproper : ∀ R : ℝ, ∃ S : ℝ, ∀ z∈U, S≤‖z‖ → R≤‖F z‖) :
    ∀ R : ℝ, ∃ S : ℝ, ∀ z∈closure U, S≤‖z‖ → R≤‖F z‖ := by
  intro R
  obtain ⟨S,hS⟩ := hproper R
  refine ⟨S+1,fun z hz hlarge=>?_⟩
  have : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hnorm : Tendsto (fun w : ℂ=>‖w‖) (𝓝[U] z) (𝓝 ‖z‖) :=
    continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ w : ℂ in 𝓝[U] z, S≤‖w‖ :=
    (hnorm.eventually_const_lt (by linarith : S<‖z‖)).mono fun _ h=>h.le
  have hbound : ∀ᶠ w : ℂ in 𝓝[U] z, R≤‖F w‖ := by
    filter_upwards [hnear,self_mem_nhdsWithin] with w hw hwU
    exact hS w hwU hw
  exact isClosed_Ici.mem_of_tendsto
    (continuous_norm.continuousAt.tendsto.comp ((hFc z hz).mono subset_closure)) hbound

/-- Filter-form properness implies the explicit norm bounds used above. -/
theorem norm_proper_of_tendsto_cobounded
    {F : ℂ→ℂ} {U : Set ℂ}
    (hproper : Tendsto F (cobounded ℂ⊓𝓟 U) (cobounded ℂ)) :
    ∀ R : ℝ, ∃ S : ℝ, ∀ z∈U, S≤‖z‖ → R≤‖F z‖ := by
  intro R
  have h := (tendsto_norm_cobounded_atTop.comp hproper).eventually
    (eventually_ge_atTop R)
  rw [eventually_inf_principal,hasBasis_cobounded_norm.eventually_iff] at h
  obtain ⟨S,_,hS⟩ := h
  exact ⟨S,fun z hz hzS=>hS hzS hz⟩

/-- Usable form for an actual upper-half-plane map: only properness through
the open source is required; continuity supplies the boundary control. -/
theorem bijOn_of_tendsto_cobounded_boundary_image
    {F : ℂ→ℂ} {U D : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hFd : DifferentiableOn ℂ F U) (hFi : InjOn F U)
    (hFc : ContinuousOn F (closure U))
    (hproper : Tendsto F (cobounded ℂ⊓𝓟 U) (cobounded ℂ))
    (hDo : IsOpen D) (hDc : IsPreconnected D)
    (hboundary : F '' frontier U=frontier D)
    (hmeet : (F '' U∩D).Nonempty) : BijOn F U D :=
  bijOn_of_proper_boundary_image hUo hUc hFd hFi hFc
    (norm_proper_closure_of_norm_proper hFc (norm_proper_of_tendsto_cobounded hproper))
    hDo hDc hboundary hmeet
#print axioms closure_image_eq_image_closure_of_norm_proper
#print axioms eq_of_open_preconnected_of_frontier_eq
#print axioms bijOn_of_proper_boundary_image

#print axioms norm_proper_closure_of_norm_proper
#print axioms norm_proper_of_tendsto_cobounded
#print axioms bijOn_of_tendsto_cobounded_boundary_image

end Cantor.Operators


