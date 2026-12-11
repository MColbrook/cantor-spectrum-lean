module

public import Cantor.InverseSpectral.Comb.OriginFiber
public import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence

/-! # The two actual boundary branches of a finite comb

Only interior injectivity is used to carry the real source boundary to
the comb frontier. The imaginary axis and the remainder of the frontier
are then separated by two closed sets meeting only at the origin.
Consequently a connected boundary arc avoiding zero stays on one branch.
There is no global boundary injectivity premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem exists_positive_position_floor :
    ∃ a : ℝ, 0 < a ∧ ∀ j, a ≤ D.position j := by
  have hc : IsClosed (range D.position) := (Set.finite_range D.position).isClosed
  have hz : (0 : ℝ) ∉ range D.position := by
    rintro ⟨j,hj⟩
    exact (D.position_pos j).ne' hj
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl 0 hz
  refine ⟨a,ha,fun j => ?_⟩
  by_contra hn
  have hm : D.position j ∈ ball (0:ℝ) a := by
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (D.position_pos j)]
      using lt_of_not_ge hn
  exact hball hm ⟨j,rfl⟩

theorem real_boundary_mem_frontier {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (x : ℝ) :
    F (x:ℂ) ∈ D.boundary := by
  have hclosed : ContinuousOn F (closure upperHalfPlaneSet) := by
    rwa [closure_upper_eq_closed_halfplane]
  have hx : (x:ℂ) ∈ frontier upperHalfPlaneSet := by
    rw [isOpen_upperHalfPlaneSet.frontier_eq,closure_upper_eq_closed_halfplane]
    refine ⟨by simp,?_⟩
    change ¬ 0 < (x:ℂ).im
    simp
  have h := image_frontier_subset_frontier_image isOpen_upperHalfPlaneSet
    hFd hFU.injOn hclosed (fun _ _ => rfl) ⟨x,hx,rfl⟩
  rwa [hFU.image_eq,D.frontier_domain] at h

theorem boundary_nonzero_of_real_ne_zero {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    {x : ℝ} (hx : x ≠ 0) : F (x:ℂ) ≠ 0 := by
  intro heq
  apply hx
  exact D.origin_fiber_subsingleton hFc hFd hFU hFinf heq (by simpa using hF0)

theorem boundary_component_constant {f : ℝ → ℂ} {s : Set ℝ}
    (hs : IsPreconnected s) (hfc : ContinuousOn f s)
    (hfB : ∀ x ∈ s, f x ∈ D.boundary)
    (hf0 : ∀ x ∈ s, f x ≠ 0) :
    (∀ x ∈ s, (f x).re = 0) ∨ (∀ x ∈ s, 0 < (f x).re) := by
  obtain ⟨a,ha,hapos⟩ := D.exists_positive_position_floor
  let A : Set ℂ := {z | z.re = 0 ∧ 0 ≤ z.im}
  let B : Set ℂ := {z | 0 ≤ z.re ∧ z.im = 0} ∪ {z | a ≤ z.re ∧ 0 ≤ z.im}
  have hAc : IsClosed A :=
    (isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hBc : IsClosed B :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)).union
        ((isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le continuous_const Complex.continuous_im))
  have hcover : D.boundary ⊆ A ∪ B := by
    intro z hz
    rcases hz with (hz | hz) | hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inl hz
    · obtain ⟨him,j,hre,hh⟩ := hz
      exact Or.inr (Or.inr ⟨hre ▸ hapos j,him.le⟩)
  have hinter {z : ℂ} (hzA : z ∈ A) (hzB : z ∈ B) : z = 0 := by
    rcases hzB with hzB | hzB
    · exact Complex.ext hzA.1 hzB.2
    · exact False.elim (by linarith [hzA.1,hzB.1])
  by_cases hall : ∀ x ∈ s, (f x).re = 0
  · exact Or.inl hall
  · right
    push_neg at hall
    obtain ⟨y,hy,hyre⟩ := hall
    have hyB : f y ∈ B := (hcover (hfB y hy)).resolve_left (fun h => hyre h.1)
    intro x hx
    have hxB := hfB x hx
    have hxnonneg : 0 ≤ (f x).re := by
      rcases hxB with (h | h) | h
      · exact h.1
      · exact h.1.symm ▸ le_rfl
      · obtain ⟨_,j,hre,_⟩ := h
        exact hre ▸ (D.position_pos j).le
    apply lt_of_le_of_ne hxnonneg
    intro hxzero
    have hxA : f x ∈ A := by
      refine ⟨hxzero.symm,?_⟩
      have hfront : f x ∈ frontier D.domain := by
        rwa [D.frontier_domain]
      have hcl : f x ∈ closedQuadrant := by
        rw [← D.closure_domain]
        exact frontier_subset_closure hfront
      exact hcl.2
    obtain ⟨z,⟨t,ht,htz⟩,hzA,hzB⟩ :=
      (isPreconnected_closed_iff.mp (hs.image f hfc)) A B hAc hBc
        (by rintro _ ⟨t,ht,rfl⟩;exact hcover (hfB t ht))
        ⟨f x,⟨x,hx,rfl⟩,hxA⟩ ⟨f y,⟨y,hy,rfl⟩,hyB⟩
    exact hf0 t ht (htz.trans (hinter hzA hzB))

#print axioms exists_positive_position_floor
#print axioms real_boundary_mem_frontier
#print axioms boundary_nonzero_of_real_ne_zero
#print axioms boundary_component_constant

end Cantor.InverseSpectral.Comb.Data
