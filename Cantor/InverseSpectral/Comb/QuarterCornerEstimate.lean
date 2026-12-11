module

public import Cantor.InverseSpectral.Comb.QuarterCornerRoot
public import Cantor.InverseSpectral.Comb.HalfDiskRemovable

/-! # A constructed endpoint and uniform modulus at an actual quarter corner

Squaring straightens the quarter disk. The actual reflected half-disk
map is bounded and its puncture is removable, so the endpoint exists.
The resulting estimate is quadratic in the original corner coordinate:
`norm(f z-v) ≤ (2*M/R²)*norm(z)²`. This is stronger than the linear
modulus needed for fixed-genus endpoint convergence. Both boundary axes
are included, and no value or limit at the corner is an input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter Metric Set
open scoped Topology

theorem exists_quarter_corner_extension {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedQuarterPunctured R))
    (hfd : DifferentiableOn ℂ f (openQuarterDisk R))
    (hreal : ∀z∈closedQuarterPunctured R,z.im = 0 ∨ z.re = 0 → (f z).im = 0)
    (hbound : ∀z∈closedQuarterPunctured R,‖f z‖ ≤ M) :
    ∃ (g : ℂ → ℂ) (v : ℂ),DifferentiableOn ℂ g (ball 0 (R^2)) ∧ v = g 0 ∧
      (∀w∈ball (0:ℂ) (R^2),‖g w‖ ≤ M) ∧
      (∀z∈closedQuarterPunctured R,g (z^2) = f z) ∧
      (∀z∈closedQuarterPunctured R,‖f z-v‖ ≤ (2*M/(R^2))*‖z‖^2) ∧
      Tendsto f (𝓝[closedQuarterPunctured R] (0:ℂ)) (𝓝 v) := by
  have hr : 0 < R^2 := sq_pos_of_pos hR
  obtain ⟨g,hgd,hgb,hge,hgmod⟩ := exists_bounded_halfDisk_extension (f:=quarterRootPullback f) hr
    (continuousOn_quarterRootPullback hR hfc)
    (differentiableOn_quarterRootPullback hR hfd)
    (fun z hz hz0 hzi => quarterRootPullback_real_boundary hR hreal ⟨hz,hzi.ge,hz0⟩ hzi)
    (fun z hz hzi hz0 => quarterRootPullback_bound hR hbound ⟨hz,hzi,hz0⟩)
  have hsqmem (z : ℂ) (hz : z ∈ closedQuarterPunctured R) : z^2 ∈ ball (0:ℂ) (R^2) := by
    rw [mem_ball,dist_zero_right,norm_pow]
    have hprod := mul_pos (sub_pos.mpr hz.1) (add_pos_of_pos_of_nonneg hR (norm_nonneg z))
    nlinarith
  have hmatch (z : ℂ) (hz : z ∈ closedQuarterPunctured R) : g (z^2) = f z := by
    have hzi : 0 ≤ (z^2).im := by
      simpa only [pow_two,Complex.mul_im] using
        add_nonneg (mul_nonneg hz.2.1 hz.2.2.1) (mul_nonneg hz.2.2.1 hz.2.1)
    exact (hge ⟨by simpa only [mem_ball,dist_zero_right] using hsqmem z hz,
      hzi,pow_ne_zero 2 hz.2.2.2⟩).trans
      (quarterRootPullback_square hz.2.1 hz.2.2.1 hz.2.2.2)
  refine ⟨g,g 0,hgd,rfl,hgb,hmatch,?_,?_⟩
  · intro z hz
    rw [← hmatch z hz,← norm_pow]
    exact hgmod (z^2) (hsqmem z hz)
  · have hcont : ContinuousAt (fun z : ℂ => g (z^2)) (0:ℂ) := by
      have hgc := (hgd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
      have hgc' : ContinuousAt g ((0:ℂ)^2) := by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hgc
      have hp : ContinuousAt (fun z : ℂ => z^2) (0:ℂ) := continuousAt_id.pow 2
      exact ContinuousAt.comp (g:=g) (f:=fun z : ℂ => z^2) (x:=(0:ℂ)) hgc' hp
    have hlim : Tendsto (fun z : ℂ => g (z^2)) (𝓝[closedQuarterPunctured R] (0:ℂ)) (𝓝 (g 0)) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hmatch z hz

#print axioms exists_quarter_corner_extension

end Cantor.InverseSpectral.Comb
