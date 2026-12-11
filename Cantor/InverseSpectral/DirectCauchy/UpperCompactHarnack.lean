module

public import Cantor.InverseSpectral.DirectCauchy.ScaledBoundaryHarnack
public import TauCeti.Analysis.PDE.Harnack.Basic

/-! # Actual two-sided Harnack comparison on a fixed upper compact set -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace

theorem exists_upper_compact_reference_comparison {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃C : ℝ, 1 ≤ C ∧ ∀u : ℂ → ℝ,
      HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 4) →
      (∀z ∈ UpperHalfPlane.upperHalfPlaneSet ∩ ball (0 : ℂ) 4, 0 ≤ u z) →
      ∀z ∈ closedBall (0 : ℂ) 3, δ ≤ z.im → u z ≤ C*u I ∧ u I ≤ C*u z := by
  let U : Set ℂ := UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 4
  let K : Set ℂ := closedBall 0 3 ∩ {z : ℂ | δ ≤ z.im}
  have hU : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet.inter isOpen_ball
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) 4)).isPreconnected
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 3).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hKU : K ⊆ U := by
    intro z hz
    have hn : ‖z‖ ≤ 3 := mem_closedBall_zero_iff.mp hz.1
    have hi : δ ≤ z.im := hz.2
    exact ⟨hδ.trans_le hi,mem_ball_zero_iff.mpr (by linarith)⟩
  have href : I ∈ K := ⟨by norm_num,by simpa using hδ1⟩
  obtain ⟨C,hC,hbound⟩ := hK.harnack_inequality hU hUc hKU
  refine ⟨C+1,by linarith,?_⟩
  intro u hu hn z hz hi
  have hzK : z ∈ K := ⟨hz,hi⟩
  have hnref := hn I (hKU href)
  have hnz := hn z (hKU hzK)
  exact ⟨(hbound u hu hn z hzK I href).trans (by nlinarith),
    (hbound u hu hn I href z hzK).trans (by nlinarith)⟩

#print axioms exists_upper_compact_reference_comparison

end Cantor.InverseSpectral.DirectCauchy
