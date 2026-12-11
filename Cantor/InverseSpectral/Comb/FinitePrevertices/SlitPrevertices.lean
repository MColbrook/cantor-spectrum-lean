module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.FiberInterior
public import Cantor.InverseSpectral.Realization.FiniteGapData

/-! # Constructed actual slit prevertices and the exact finite carrier

The endpoints are obtained from the real-coordinate fibers of the
genuine normalized map. Positive slit heights make every interval
nondegenerate. Their interiors are exactly the positive imaginary
boundary values, and ordered slit positions give strictly separated
physical gaps. No endpoint data or spectral-carrier identity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

structure SlitPrevertices {J : Type*} (D : Comb.Data J) (F : ℂ → ℂ) where
  left : J → ℝ
  right : J → ℝ
  left_pos : ∀ j, 0 < left j
  width_pos : ∀ j, left j < right j
  fiber : ∀ (j : J) (x : ℝ), (F (x:ℂ)).re = D.position j ↔ x ∈ Icc (left j) (right j)
  left_im_zero : ∀ j, (F (left j:ℂ)).im = 0
  right_im_zero : ∀ j, (F (right j:ℂ)).im = 0
  interior_im_pos : ∀ (j : J) (x : ℝ), x ∈ Ioo (left j) (right j) → 0 < (F (x:ℂ)).im

namespace Data

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem exists_slit_prevertices {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))
    (hheight : ∀ j, 0 < D.height j) : Nonempty (SlitPrevertices D F) := by
  choose a b ha hab hfiber using fun j =>
    D.exists_slit_position_interval hFc hFd hFU hF0 hFinf hFas j
  refine ⟨⟨a,b,ha,?_,hfiber,?_,?_,?_⟩⟩
  · intro j
    exact D.slit_interval_nondegenerate hFc hFd hFU hFinf (hheight j) (hab j) (hfiber j)
  · intro j
    exact (D.slit_interval_endpoints_real hFc hFd hFU (hab j) (hfiber j)).1
  · intro j
    exact (D.slit_interval_endpoints_real hFc hFd hFU (hab j) (hfiber j)).2
  · intro j x hx
    exact D.slit_interval_interior_im_pos hFc hFd hFU (hfiber j) hx

end Data

namespace SlitPrevertices

variable {J : Type*} {D : Comb.Data J} {F : ℂ → ℂ} (P : SlitPrevertices D F)

theorem separated_of_position_lt (hmono : Monotone (fun x : ℝ => (F (x:ℂ)).re))
    {i j : J} (hij : D.position i < D.position j) : P.right i < P.left j := by
  by_contra hn
  have hleft := (P.fiber j (P.left j)).mpr ⟨le_rfl,(P.width_pos j).le⟩
  have hright := (P.fiber i (P.right i)).mpr ⟨(P.width_pos i).le,le_rfl⟩
  have h := hmono (le_of_not_gt hn)
  change (F (P.left j:ℂ)).re ≤ (F (P.right i:ℂ)).re at h
  rw [hleft,hright] at h
  exact hij.not_ge h

def toFiniteGapData {N : ℕ} {D : Comb.Data (Fin N)} {F : ℂ → ℂ}
    (P : SlitPrevertices D F) (hposition : StrictMono D.position)
    (hmono : Monotone (fun x : ℝ => (F (x:ℂ)).re)) : Realization.FiniteGapData N where
  left := P.left
  right := P.right
  left_pos := P.left_pos
  width_pos := P.width_pos
  separated := fun i j hij => P.separated_of_position_lt hmono (hposition hij)

theorem boundary_im_zero_iff [Finite J]
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    {x : ℝ} (hx : 0 ≤ x) :
    (F (x:ℂ)).im = 0 ↔ x ∉ ⋃ j, Ioo (P.left j) (P.right j) := by
  constructor
  · intro hzero hmem
    obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
    exact (P.interior_im_pos j x hj).ne' hzero
  · intro hnot
    by_cases hx0 : x = 0
    · simp [hx0,hF0]
    have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hrep := (D.real_boundary_axes hFc hFd hFU hF0 hFinf).2 x hxp
    have hB := D.real_boundary_mem_frontier hFc hFd hFU x
    rcases hB with (h | h) | h
    · exact h.2
    · exact False.elim (hrep.ne' h.1)
    · obtain ⟨him,j,hre,_⟩ := h
      have hmem := (P.fiber j x).mp hre
      have hn : x ∉ Ioo (P.left j) (P.right j) := fun hm => hnot (mem_iUnion.mpr ⟨j,hm⟩)
      have heq : x = P.left j ∨ x = P.right j := by
        by_cases hl : x = P.left j
        · exact Or.inl hl
        · right
          by_contra hr
          exact hn ⟨lt_of_le_of_ne hmem.1 (Ne.symm hl),lt_of_le_of_ne hmem.2 hr⟩
      rcases heq with heq | heq
      · simpa only [heq] using P.left_im_zero j
      · simpa only [heq] using P.right_im_zero j

#print axioms separated_of_position_lt
#print axioms toFiniteGapData
#print axioms boundary_im_zero_iff

end SlitPrevertices

#print axioms Data.exists_slit_prevertices

end Cantor.InverseSpectral.Comb
