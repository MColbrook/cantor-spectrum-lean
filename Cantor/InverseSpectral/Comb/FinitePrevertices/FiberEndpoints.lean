module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.CompactFibers

/-! # The real endpoints of actual finite slit fibers

At a boundary point with positive imaginary value and positive real
coordinate, continuity and the discreteness of the finite slit positions
force the real boundary coordinate to be locally constant. Therefore
the endpoints of a compact slit-position fiber have zero imaginary
value. A genuinely positive slit height makes its fiber nondegenerate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem boundary_re_eventually_constant {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) {x : ℝ} {j : J}
    (hre : (F (x:ℂ)).re = D.position j) (him : 0 < (F (x:ℂ)).im) :
    ∀ᶠ y : ℝ in 𝓝 x, (F (y:ℂ)).re = D.position j := by
  let T : Set ℝ := D.position '' {k | k ≠ j}
  have hT : IsClosed T := ((Set.toFinite {k : J | k ≠ j}).image D.position).isClosed
  have hu : D.position j ∉ T := by
    rintro ⟨k,hk,hkj⟩
    exact hk (D.position_injective hkj)
  have hc := continuous_real_boundary hFc
  have hn := (Complex.continuous_re.comp hc).continuousAt.eventually_mem
    (hT.isOpen_compl.mem_nhds (hre ▸ hu))
  have hip := (Complex.continuous_im.comp hc).continuousAt.eventually
    (lt_mem_nhds him)
  have hrp := (Complex.continuous_re.comp hc).continuousAt.eventually
    (lt_mem_nhds (hre ▸ D.position_pos j))
  filter_upwards [hn,hip,hrp] with y hyT hyim hyre
  have hB := D.real_boundary_mem_frontier hFc hFd hFU y
  rcases hB with (h | h) | h
  · exact False.elim (hyim.ne' h.2)
  · exact False.elim (hyre.ne' h.1)
  · obtain ⟨_,k,hk,_⟩ := h
    by_cases hkj : k = j
    · simpa only [hkj] using hk
    · exact False.elim (hyT ⟨k,hkj,hk.symm⟩)

theorem slit_interval_endpoints_real {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) {j : J} {a b : ℝ} (hab : a ≤ b)
    (hfiber : ∀ x : ℝ, (F (x:ℂ)).re = D.position j ↔ x ∈ Icc a b) :
    (F (a:ℂ)).im = 0 ∧ (F (b:ℂ)).im = 0 := by
  have hnonneg (x : ℝ) : 0 ≤ (F (x:ℂ)).im := by
    have hcl : F (x:ℂ) ∈ closure D.domain := D.mapsTo_closed_halfplane_closure hFc hFU (by simp)
    rw [D.closure_domain] at hcl
    exact hcl.2
  constructor
  · by_contra hn
    have hp : 0 < (F (a:ℂ)).im := lt_of_le_of_ne (hnonneg a) (Ne.symm hn)
    have hevent := D.boundary_re_eventually_constant hFc hFd hFU
      ((hfiber a).mpr ⟨le_rfl,hab⟩) hp
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hevent
    have hx : a-r/2 ∈ ball a r := by
      rw [mem_ball,Real.dist_eq,abs_of_neg (by linarith : a-r/2-a < 0)]
      linarith
    have h := (hfiber (a-r/2)).mp (hball hx)
    linarith [h.1]
  · by_contra hn
    have hp : 0 < (F (b:ℂ)).im := lt_of_le_of_ne (hnonneg b) (Ne.symm hn)
    have hevent := D.boundary_re_eventually_constant hFc hFd hFU
      ((hfiber b).mpr ⟨hab,le_rfl⟩) hp
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hevent
    have hx : b+r/2 ∈ ball b r := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < b+r/2-b)]
      linarith
    have h := (hfiber (b+r/2)).mp (hball hx)
    linarith [h.2]

theorem slit_interval_nondegenerate {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    {j : J} (hj : 0 < D.height j) {a b : ℝ} (hab : a ≤ b)
    (hfiber : ∀ x : ℝ, (F (x:ℂ)).re = D.position j ↔ x ∈ Icc a b) : a < b := by
  have hend := (D.slit_interval_endpoints_real hFc hFd hFU hab hfiber).1
  obtain ⟨c,hc⟩ := D.exists_real_boundary_preimage hFc hFU hFinf
    (w := ⟨D.position j,D.height j⟩) (Or.inr ⟨hj,j,rfl,le_rfl⟩)
  have hcmem := (hfiber c).mp (congrArg Complex.re hc)
  apply lt_of_le_of_ne hab
  intro heq
  have hca : c = a := by linarith [hcmem.1,hcmem.2]
  have hi := congrArg Complex.im hc
  rw [hca,hend] at hi
  exact hj.ne' hi.symm

#print axioms boundary_re_eventually_constant
#print axioms slit_interval_endpoints_real
#print axioms slit_interval_nondegenerate

end Cantor.InverseSpectral.Comb.Data
