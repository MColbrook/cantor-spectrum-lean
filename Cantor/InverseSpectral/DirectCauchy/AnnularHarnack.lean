module

public import Cantor.InverseSpectral.DirectCauchy.ScaledCarleson
public import TauCeti.Analysis.PDE.Harnack.Basic
public import Mathlib.Analysis.Complex.Convex

/-! # A fixed genuine Harnack comparison away from an inner pole disk

Three overlapping convex upper domains form an actual connected open
set in the annulus. Its fixed compact core contains all comparison
points needed for the near-real Carleson estimates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace

def annularUpperRight : Set ℂ :=
  ({z : ℂ | (1/4 : ℝ) < z.re} ∩ UpperHalfPlane.upperHalfPlaneSet) ∩ ball 0 4

def annularUpperLeft : Set ℂ :=
  ({z : ℂ | z.re < (-1/4 : ℝ)} ∩ UpperHalfPlane.upperHalfPlaneSet) ∩ ball 0 4

def annularUpperTop : Set ℂ := {z : ℂ | (1/4 : ℝ) < z.im} ∩ ball 0 4

def annularUpperCore : Set ℂ := (annularUpperRight ∪ annularUpperTop) ∪ annularUpperLeft

def annularUpperCompact : Set ℂ :=
  (closedBall 0 3 ∩ {z : ℂ | (3/4 : ℝ) ≤ ‖z‖}) ∩ {z : ℂ | (1/16 : ℝ) ≤ z.im}

theorem isOpen_preconnected_annularUpperCore :
    IsOpen annularUpperCore ∧ IsPreconnected annularUpperCore := by
  have hr : IsOpen annularUpperRight :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      UpperHalfPlane.isOpen_upperHalfPlaneSet).inter isOpen_ball
  have hl : IsOpen annularUpperLeft :=
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      UpperHalfPlane.isOpen_upperHalfPlaneSet).inter isOpen_ball
  have ht : IsOpen annularUpperTop :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hrc : IsPreconnected annularUpperRight :=
    (((convex_halfSpace_re_gt (1/4)).inter (convex_halfSpace_im_gt 0)).inter
      (convex_ball (0 : ℂ) 4)).isPreconnected
  have hlc : IsPreconnected annularUpperLeft :=
    (((convex_halfSpace_re_lt (-1/4)).inter (convex_halfSpace_im_gt 0)).inter
      (convex_ball (0 : ℂ) 4)).isPreconnected
  have htc : IsPreconnected annularUpperTop :=
    ((convex_halfSpace_im_gt (1/4)).inter (convex_ball (0 : ℂ) 4)).isPreconnected
  have hpNorm : ‖(1 : ℂ)+I‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖+‖I‖ := norm_add_le _ _
      _ = 2 := by norm_num
  have hmNorm : ‖(-1 : ℂ)+I‖ ≤ 2 := by
    calc
      _ ≤ ‖(-1 : ℂ)‖+‖I‖ := norm_add_le _ _
      _ = 2 := by norm_num
  have hpBall : (1 : ℂ)+I ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr (by linarith)
  have hmBall : (-1 : ℂ)+I ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr (by linarith)
  have hpR : (1 : ℂ)+I ∈ annularUpperRight := ⟨by norm_num, hpBall⟩
  have hpT : (1 : ℂ)+I ∈ annularUpperTop := ⟨by norm_num, hpBall⟩
  have hmL : (-1 : ℂ)+I ∈ annularUpperLeft := ⟨by norm_num, hmBall⟩
  have hmT : (-1 : ℂ)+I ∈ annularUpperTop := ⟨by norm_num, hmBall⟩
  exact ⟨(hr.union ht).union hl,
    (hrc.union _ hpR hpT htc).union _ (Or.inr hmT) hmL hlc⟩

theorem annularUpperCore_subset :
    annularUpperCore ⊆ {z : ℂ | 0 < z.im ∧ (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} := by
  intro z hz
  rcases hz with (hz | hz) | hz
  · exact ⟨hz.1.2,hz.1.1.trans_le z.re_le_norm,mem_ball_zero_iff.mp hz.2⟩
  · have hi : (1/4 : ℝ) < z.im := hz.1
    exact ⟨by linarith,hi.trans_le z.im_le_norm,mem_ball_zero_iff.mp hz.2⟩
  · refine ⟨hz.1.2,?_,mem_ball_zero_iff.mp hz.2⟩
    have h := (le_abs_self (-z.re)).trans (by simpa only [abs_neg] using abs_re_le_norm z)
    have hr : z.re < (-1/4 : ℝ) := hz.1.1
    linarith

theorem isCompact_annularUpperCompact : IsCompact annularUpperCompact :=
  ((isCompact_closedBall (0 : ℂ) 3).inter_right
    (isClosed_le continuous_const continuous_norm)).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

theorem annularUpperCompact_subset : annularUpperCompact ⊆ annularUpperCore := by
  intro z hz
  have hn : ‖z‖ ≤ 3 := mem_closedBall_zero_iff.mp hz.1.1
  have hlo : (3/4 : ℝ) ≤ ‖z‖ := hz.1.2
  have hi : (1/16 : ℝ) ≤ z.im := hz.2
  have hpos : 0 < z.im := by linarith
  have hb : z ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr (by linarith)
  by_cases ht : (1/4 : ℝ) < z.im
  · exact Or.inl (Or.inr ⟨ht,hb⟩)
  by_cases hr : (1/4 : ℝ) < z.re
  · exact Or.inl (Or.inl ⟨⟨hr,hpos⟩,hb⟩)
  by_cases hl : z.re < (-1/4 : ℝ)
  · exact Or.inr ⟨⟨hl,hpos⟩,hb⟩
  have habs : |z.re| ≤ (1/4 : ℝ) := abs_le.mpr ⟨by linarith,le_of_not_gt hr⟩
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hpos] at hnorm
  linarith [le_of_not_gt ht]

theorem exists_uniform_annular_upper_comparison :
    ∃C : ℝ, 0 ≤ C ∧ ∀u : ℂ → ℝ,
      HarmonicOnNhd u {z : ℂ | 0 < z.im ∧ (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} →
      (∀z, 0 < z.im → (1/4 : ℝ) < ‖z‖ → ‖z‖ < 4 → 0 ≤ u z) →
      ∀z ∈ annularUpperCompact, u z ≤ C*u (2*I) := by
  obtain ⟨C,hC,hbound⟩ := isCompact_annularUpperCompact.harnack_inequality
    isOpen_preconnected_annularUpperCore.1 isOpen_preconnected_annularUpperCore.2
    annularUpperCompact_subset
  refine ⟨C,hC,fun u hu hn z hz => hbound u (hu.mono annularUpperCore_subset) ?_ z hz (2*I) ?_⟩
  · intro w hw
    have h := annularUpperCore_subset hw
    exact hn w h.1 h.2.1 h.2.2
  · norm_num [annularUpperCompact,norm_mul]

#print axioms isOpen_preconnected_annularUpperCore
#print axioms annularUpperCore_subset
#print axioms isCompact_annularUpperCompact
#print axioms annularUpperCompact_subset
#print axioms exists_uniform_annular_upper_comparison

end Cantor.InverseSpectral.DirectCauchy
