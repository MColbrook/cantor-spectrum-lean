module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.BoundaryGeometry

/-! # Local real boundary values of the square and the finite exterior

Finite positive slit positions keep the origin free of slits. Thus the
square of an actual comb map has real boundary values near zero. The
other geometric observation is that every non-axis boundary point of a
finite comb has bounded norm. These are consequences of actual frontier
membership, without a boundary-axis assignment premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem continuous_real_boundary {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im}) :
    Continuous (fun x : ℝ => F (x:ℂ)) :=
  continuousOn_univ.mp (hFc.comp Complex.continuous_ofReal.continuousOn (by
    intro x hx
    simp))

theorem exists_origin_square_real_interval {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ioo (-r) r, ((F (x:ℂ))^2).im = 0 := by
  obtain ⟨a,ha,hapos⟩ := D.exists_positive_position_floor
  have hc := (continuous_real_boundary hFc).continuousAt (x:=0)
  obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.mp hc a ha
  refine ⟨r,hr,fun x hx => ?_⟩
  have hxr : dist x 0 < r := by
    simpa only [Real.dist_eq,sub_zero,abs_lt,mem_Ioo] using hx
  have hnorm : ‖F (x:ℂ)‖ < a := by
    simpa only [Complex.ofReal_zero,hF0,dist_zero_right] using hnear hxr
  have hB := D.real_boundary_mem_frontier hFc hFd hFU x
  have haxes : (F (x:ℂ)).re = 0 ∨ (F (x:ℂ)).im = 0 := by
    rcases hB with (h | h) | h
    · exact Or.inr h.2
    · exact Or.inl h.1
    · obtain ⟨_,j,hre,_⟩ := h
      exact False.elim ((hapos j).not_gt (hre ▸ (Complex.re_le_norm _).trans_lt hnorm))
  rcases haxes with h | h <;> simp [pow_two,Complex.mul_im,h]

theorem square_im_pos_of_mem_upper {F : ℂ → ℂ}
    (hFU : BijOn F upperHalfPlaneSet D.domain) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    0 < ((F z)^2).im := by
  obtain ⟨hr,hi,_⟩ := hFU.mapsTo hz
  simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hr hi) (mul_pos hi hr)

theorem exists_boundary_axis_norm_cutoff :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ D.boundary, R < ‖z‖ → z.re = 0 ∨ z.im = 0 := by
  letI : Fintype J := Fintype.ofFinite J
  let R : ℝ := 1 + (∑j : J, D.position j) + ∑'j, D.height j
  have hs : 0 ≤ ∑j : J, D.position j := Finset.sum_nonneg (fun j _ => (D.position_pos j).le)
  have hR : 0 < R := by dsimp [R];linarith [D.total_height_nonneg]
  refine ⟨R,hR,fun z hz hnorm => ?_⟩
  rcases hz with (h | h) | h
  · exact Or.inr h.2
  · exact Or.inl h.1
  · obtain ⟨him,j,hre,hh⟩ := h
    have hj : D.position j ≤ ∑k : J, D.position k :=
      Finset.single_le_sum (fun k _ => (D.position_pos k).le) (Finset.mem_univ j)
    have hbound : ‖z‖ ≤ (∑k : J, D.position k) + ∑'k, D.height k := by
      apply (Complex.norm_le_abs_re_add_abs_im z).trans
      rw [hre,abs_of_pos (D.position_pos j),abs_of_pos him]
      exact add_le_add hj (hh.trans (D.height_le_total j))
    exact False.elim (by dsimp [R] at hnorm;linarith)

#print axioms continuous_real_boundary
#print axioms exists_origin_square_real_interval
#print axioms square_im_pos_of_mem_upper
#print axioms exists_boundary_axis_norm_cutoff

end Cantor.InverseSpectral.Comb.Data
