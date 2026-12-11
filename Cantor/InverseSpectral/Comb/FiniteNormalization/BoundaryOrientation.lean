module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.BoundaryLocal
public import Cantor.InverseSpectral.Comb.PickBoundaryMonotone

/-! # The derived orientation of finite-comb boundary axes

The square of the map is a genuine Pick function. Its real boundary
monotonicity near the fixed origin determines the orientation of the two
frontier branches. Connectedness then propagates this orientation along
the entire negative and positive real source rays.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem real_boundary_axes {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    (∀ x : ℝ, x ≤ 0 → (F (x:ℂ)).re = 0) ∧
      (∀ x : ℝ, 0 < x → 0 < (F (x:ℂ)).re) := by
  obtain ⟨r,hr,hreal⟩ := D.exists_origin_square_real_interval hFc hFd hFU hF0
  have hmono := Comb.monotoneOn_real_boundary_of_pick
    (hFc.pow 2) (hFd.pow 2)
    (fun z hz => (D.square_im_pos_of_mem_upper hFU hz).le)
    (a := -r/2) (b := r/2) (by
      intro x hx
      exact hreal x ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hzero : (0 : ℝ) ∈ Icc (-r/2) (r/2) := ⟨by linarith,by linarith⟩
  have hneg : -r/4 < (0 : ℝ) := by linarith
  have hpos : (0 : ℝ) < r/4 := by linarith
  have hnloc : (F ((-r/4:ℝ):ℂ)).re = 0 := by
    have hs := hmono (a := -r/4) (b := 0)
      ⟨by linarith,by linarith⟩ hzero hneg.le
    change (F ((-r/4:ℝ):ℂ)^2).re ≤ (F (0:ℂ)^2).re at hs
    simp only [Complex.ofReal_zero,hF0,zero_pow (by decide : 2 ≠ 0),Complex.zero_re] at hs
    have hi := hreal (-r/4) ⟨by linarith,by linarith⟩
    have hn := D.boundary_nonzero_of_real_ne_zero hFc hFd hFU hF0 hFinf hneg.ne
    have hq : F ((-r/4:ℝ):ℂ) ∈ closedQuadrant := by
      rw [← D.closure_domain]
      exact D.mapsTo_closed_halfplane_closure hFc hFU (by simp)
    have hmul : (F ((-r/4:ℝ):ℂ)).re * (F ((-r/4:ℝ):ℂ)).im = 0 := by
      simp only [pow_two,Complex.mul_im] at hi
      nlinarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · have hsq : (F ((-r/4:ℝ):ℂ)).re ^ 2 ≤ 0 := by
        simpa only [pow_two,Complex.mul_re,h,mul_zero,sub_zero] using hs
      have hre : (F ((-r/4:ℝ):ℂ)).re = 0 := by nlinarith [sq_nonneg (F ((-r/4:ℝ):ℂ)).re]
      exact False.elim (hn (Complex.ext hre h))
  have hploc : 0 < (F ((r/4:ℝ):ℂ)).re := by
    have hs := hmono (a := 0) (b := r/4)
      hzero ⟨by linarith,by linarith⟩ hpos.le
    change (F (0:ℂ)^2).re ≤ (F ((r/4:ℝ):ℂ)^2).re at hs
    simp only [Complex.ofReal_zero,hF0,zero_pow (by decide : 2 ≠ 0),Complex.zero_re] at hs
    have hn := D.boundary_nonzero_of_real_ne_zero hFc hFd hFU hF0 hFinf hpos.ne'
    have hq : F ((r/4:ℝ):ℂ) ∈ closedQuadrant := by
      rw [← D.closure_domain]
      exact D.mapsTo_closed_halfplane_closure hFc hFU (by simp)
    apply lt_of_le_of_ne hq.1
    intro hre
    have hi : (F ((r/4:ℝ):ℂ)).im = 0 := by
      simp only [pow_two,Complex.mul_re,hre,zero_mul,zero_sub] at hs
      nlinarith [sq_nonneg (F ((r/4:ℝ):ℂ)).im]
    exact hn (Complex.ext hre.symm hi)
  have hnegative := D.boundary_component_constant
    (s := Iio 0) isPreconnected_Iio (continuous_real_boundary hFc).continuousOn
    (fun x _ => D.real_boundary_mem_frontier hFc hFd hFU x)
    (fun x hx => D.boundary_nonzero_of_real_ne_zero hFc hFd hFU hF0 hFinf (ne_of_lt hx))
  have hpositive := D.boundary_component_constant
    (s := Ioi 0) isPreconnected_Ioi (continuous_real_boundary hFc).continuousOn
    (fun x _ => D.real_boundary_mem_frontier hFc hFd hFU x)
    (fun x hx => D.boundary_nonzero_of_real_ne_zero hFc hFd hFU hF0 hFinf (ne_of_gt hx))
  refine ⟨?_,?_⟩
  · intro x hx
    rcases hx.eq_or_lt with heq | hlt
    · simp [heq,hF0]
    · rcases hnegative with h | h
      · exact h x hlt
      · exact False.elim ((h (-r/4) hneg).ne' hnloc)
  · rcases hpositive with h | h
    · exact False.elim (hploc.ne' (h (r/4) hpos))
    · exact h

#print axioms real_boundary_axes

end Cantor.InverseSpectral.Comb.Data
