module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.SlitPrevertices

/-! # Exact closed-slit images of the extracted source intervals -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.SlitPrevertices

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Finite J] {D : Comb.Data J} {F : ℂ → ℂ} (P : SlitPrevertices D F)

theorem boundary_mem_slit
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (j : J) {x : ℝ}
    (hx : x ∈ Icc (P.left j) (P.right j)) :
    (F (x:ℂ)).re = D.position j ∧ 0 ≤ (F (x:ℂ)).im ∧ (F (x:ℂ)).im ≤ D.height j := by
  have hre := (P.fiber j x).mpr hx
  have hcl : F (x:ℂ) ∈ closure D.domain := D.mapsTo_closed_halfplane_closure hFc hFU (by simp)
  rw [D.closure_domain] at hcl
  refine ⟨hre,hcl.2,?_⟩
  have hB := D.real_boundary_mem_frontier hFc hFd hFU x
  rcases hB with (h | h) | h
  · rw [h.2]
    exact D.height_nonneg j
  · exact False.elim ((D.position_pos j).ne' (hre.symm.trans h.1))
  · obtain ⟨_,k,hk,hheight⟩ := h
    have hkj : k = j := D.position_injective (hk.symm.trans hre)
    simpa only [hkj] using hheight

theorem closed_slit_image
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) (j : J) :
    (fun x : ℝ => F (x:ℂ)) '' Icc (P.left j) (P.right j) =
      {z : ℂ | z.re = D.position j ∧ 0 ≤ z.im ∧ z.im ≤ D.height j} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact P.boundary_mem_slit hFc hFd hFU j hx
  · intro hz
    by_cases hzim : z.im = 0
    · refine ⟨P.left j,⟨le_rfl,(P.width_pos j).le⟩,?_⟩
      exact Complex.ext (((P.fiber j _).mpr ⟨le_rfl,(P.width_pos j).le⟩).trans hz.1.symm)
        ((P.left_im_zero j).trans hzim.symm)
    · have hzp : 0 < z.im := lt_of_le_of_ne hz.2.1 (Ne.symm hzim)
      have hB : z ∈ D.boundary := Or.inr ⟨hzp,j,hz.1,hz.2.2⟩
      obtain ⟨x,hxz⟩ := D.exists_real_boundary_preimage hFc hFU hFinf hB
      refine ⟨x,(P.fiber j x).mp ?_,hxz⟩
      exact (congrArg Complex.re hxz).trans hz.1

#print axioms boundary_mem_slit
#print axioms closed_slit_image

end Cantor.InverseSpectral.Comb.SlitPrevertices
