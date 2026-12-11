module

public import Cantor.InverseSpectral.DirectCauchy.ReferencePoleRegion
public import Cantor.InverseSpectral.DirectCauchy.OuterReferenceHarnack

/-! # Genuine reference-circle Harnack comparison on both sides

The two small pole circles stay in fixed upper or lower compact sets.
Ordinary Harnack and the actual reflection symmetry compare their
values with the common reference at 2i.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace
open scoped ComplexConjugate

theorem reference_circle_geometry {z : ℂ}
    (hz : z ∈ sphere (2*I) (1/4) ∨ z ∈ sphere (-2*I) (1/4)) :
    ‖z‖ ≤ (9/4 : ℝ) ∧ (1 ≤ z.im ∨ z.im ≤ -1) := by
  have hnorm (q : ℂ) (hq : ‖q‖=2) (hd : z ∈ sphere q (1/4)) : ‖z‖ ≤ (9/4 : ℝ) := by
    have hd' : ‖z-q‖=(1/4 : ℝ) := by simpa only [mem_sphere,dist_eq_norm] using hd
    have h := norm_add_le (z-q) q
    rw [sub_add_cancel,hd',hq] at h
    linarith
  rcases hz with hz | hz
  · have hd : ‖z-2*I‖=(1/4 : ℝ) := by simpa only [mem_sphere,dist_eq_norm] using hz
    have hi := abs_im_le_norm (z-2*I)
    rw [hd] at hi
    have hi' : |z.im-2| ≤ (1/4 : ℝ) := by convert hi using 1 <;> norm_num
    exact ⟨hnorm (2*I) (by norm_num [norm_mul]) hz,Or.inl (by linarith [(abs_le.mp hi').1])⟩
  · have hd : ‖z-(-2*I)‖=(1/4 : ℝ) := by simpa only [mem_sphere,dist_eq_norm] using hz
    have hi := abs_im_le_norm (z-(-2*I))
    rw [hd] at hi
    have hi' : |z.im+2| ≤ (1/4 : ℝ) := by convert hi using 1 <;> norm_num
    exact ⟨hnorm (-2*I) (by norm_num [norm_mul]) hz,Or.inr (by linarith [(abs_le.mp hi').2])⟩

theorem exists_uniform_reference_circle_comparison :
    ∃C : ℝ, 1 ≤ C ∧ ∀u : ℂ → ℝ,
      HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 32) →
      (∀z ∈ closedBall (0 : ℂ) 32, 0 ≤ u z) →
      (∀z ∈ closedBall (0 : ℂ) 32, u (conj z)=u z) →
      ∀z, (z ∈ sphere (2*I) (1/4) ∨ z ∈ sphere (-2*I) (1/4)) →
        u (2*I) ≤ C*u z := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_outer_reference_comparison
  refine ⟨C,hC,?_⟩
  intro u hu hn hsym z hz
  have hgeo := reference_circle_geometry hz
  have hnH (w : ℂ) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet ∩ ball (0 : ℂ) 32) : 0 ≤ u w :=
    hn w (ball_subset_closedBall hw.2)
  have hz17 : z ∈ closedBall (0 : ℂ) 17 := mem_closedBall_zero_iff.mpr (by linarith [hgeo.1])
  rcases hgeo.2 with hi | hi
  · exact (hbound u hu hnH z hz17 hi).2
  · have hcz : conj z ∈ closedBall (0 : ℂ) 17 := by simpa using hz17
    have hci : 1 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    have h := (hbound u hu hnH (conj z) hcz hci).2
    rw [hsym z (closedBall_subset_closedBall (by norm_num : (17 : ℝ) ≤ 32) hz17)] at h
    exact h

#print axioms reference_circle_geometry
#print axioms exists_uniform_reference_circle_comparison

end Cantor.InverseSpectral.DirectCauchy
