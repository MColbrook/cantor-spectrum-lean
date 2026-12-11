module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.BoundaryOrientation

/-! # The actual real exterior boundary ray of a finite comb map -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem exists_real_positive_boundary_tail {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ x → (F (x:ℂ)).im = 0 := by
  obtain ⟨B,hB,haxis⟩ := D.exists_boundary_axis_norm_cutoff
  have hcb : Tendsto (fun x : ℝ => (x:ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id)
  have harg : Tendsto (fun x : ℝ => (x:ℂ)) atTop
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
    apply tendsto_inf.mpr
    refine ⟨hcb,tendsto_principal.mpr (Eventually.of_forall ?_)⟩
    intro x
    change 0 ≤ (x:ℂ).im
    simp
  have hnorm := (tendsto_norm_cobounded_atTop.comp (hFinf.comp harg)).eventually
    (eventually_gt_atTop B)
  obtain ⟨A,hA⟩ := eventually_atTop.mp hnorm
  refine ⟨max A 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right A 1).trans hx)
  have hxnorm : B < ‖F (x:ℂ)‖ := hA x ((le_max_left A 1).trans hx)
  rcases haxis _ (D.real_boundary_mem_frontier hFc hFd hFU x) hxnorm with h | h
  · exact False.elim (((D.real_boundary_axes hFc hFd hFU hF0 hFinf).2 x hxpos).ne' h)
  · exact h

#print axioms exists_real_positive_boundary_tail

end Cantor.InverseSpectral.Comb.Data
