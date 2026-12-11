module

public import Cantor.InverseSpectral.DirectCauchy.CutoffPotential
public import TauCeti.Analysis.PDE.Harnack.Basic

/-! # A genuine common upper-half-disk reference comparison

One fixed compact set contains both the large Carleson reference and
the small reference-pole neighborhoods used in the Green comparison.
Its actual Harnack constant is independent of every carrier and function.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace

theorem exists_uniform_outer_reference_comparison :
    ∃C : ℝ, 1 ≤ C ∧ ∀u : ℂ → ℝ,
      HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 32) →
      (∀z ∈ UpperHalfPlane.upperHalfPlaneSet ∩ ball (0 : ℂ) 32, 0 ≤ u z) →
      ∀z ∈ closedBall (0 : ℂ) 17, 1 ≤ z.im →
        u z ≤ C*u (2*I) ∧ u (2*I) ≤ C*u z := by
  let U : Set ℂ := UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 32
  let K : Set ℂ := closedBall 0 17 ∩ {z : ℂ | 1 ≤ z.im}
  have hU : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet.inter isOpen_ball
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) 32)).isPreconnected
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 17).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hKU : K ⊆ U := by
    intro z hz
    have hn : ‖z‖ ≤ 17 := mem_closedBall_zero_iff.mp hz.1
    have hi : 1 ≤ z.im := hz.2
    exact ⟨by change 0 < z.im; linarith,mem_ball_zero_iff.mpr (by linarith)⟩
  have href : (2 : ℂ)*I ∈ K := by norm_num [K,norm_mul]
  obtain ⟨C,hC,hbound⟩ := hK.harnack_inequality hU hUc hKU
  refine ⟨C+1,by linarith,?_⟩
  intro u hu hn z hz hi
  have hzK : z ∈ K := ⟨hz,hi⟩
  have hnref := hn (2*I) (hKU href)
  have hnz := hn z (hKU hzK)
  exact ⟨(hbound u hu hn z hzK (2*I) href).trans (by nlinarith),
    (hbound u hu hn (2*I) href z hzK).trans (by nlinarith)⟩

#print axioms exists_uniform_outer_reference_comparison

end Cantor.InverseSpectral.DirectCauchy
