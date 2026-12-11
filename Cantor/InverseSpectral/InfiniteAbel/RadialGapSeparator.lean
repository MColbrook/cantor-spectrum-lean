module

public import Cantor.InverseSpectral.InfiniteAbel.SmoothGapSeparator

/-! # A genuine radial separator with transition inside a physical gap

Unlike a supplied contour-flux premise, this is an actual canonical
smooth bump. Its entire transition annulus lies in the chosen gap and
its real trace separates the left and right pieces of the spectrum.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti
open scoped Topology ContDiff Laplacian

def radialGapBump (a b : ℝ) (ha : 0 < a) (hab : a < b) : ContDiffBump (0 : ℂ) :=
  ⟨a,b,ha,hab⟩

theorem radialGapBump_one_left {a b x : ℝ} (ha : 0<a) (hab : a<b)
    (hx : 0≤x) (hxa : x≤a) : radialGapBump a b ha hab (x : ℂ)=1 := by
  apply (radialGapBump a b ha hab).one_of_mem_closedBall
  simpa only [radialGapBump,mem_closedBall,dist_zero_right,Complex.norm_real,
    Real.norm_of_nonneg hx] using hxa

theorem radialGapBump_zero_right {a b : ℝ} (ha : 0<a) (hab : a<b)
    {z : ℂ} (hz : b≤z.re) : radialGapBump a b ha hab z=0 := by
  apply (radialGapBump a b ha hab).zero_of_le_dist
  simpa only [radialGapBump,dist_zero_right] using hz.trans (Complex.re_le_norm z)

theorem radialGapBump_eventually_constant {a b : ℝ} (ha : 0<a) (hab : a<b)
    {z : ℂ} (hz : ‖z‖<a ∨ b<‖z‖) :
    ∃ c : ℝ, (radialGapBump a b ha hab : ℂ → ℝ)=ᶠ[𝓝 z] (fun _=>c) := by
  rcases hz with hza | hbz
  · refine ⟨1,?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hza)] with w hw
    exact (radialGapBump a b ha hab).one_of_mem_closedBall (by
      simpa only [mem_closedBall,dist_zero_right,radialGapBump] using hw.le)
  · refine ⟨0,?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hbz)] with w hw
    exact (radialGapBump a b ha hab).zero_of_le_dist (by
      simpa only [dist_zero_right,radialGapBump] using hw.le)

theorem radialGapBump_laplacian_zero_of_notmem_annulus {a b : ℝ}
    (ha : 0<a) (hab : a<b) {z : ℂ}
    (hz : z∉closedBall (0 : ℂ) b \ ball 0 a) : Δ (radialGapBump a b ha hab : ℂ → ℝ) z=0 := by
  have hnorm : ‖z‖<a ∨ b<‖z‖ := by
    by_cases hzb : ‖z‖≤b
    · exact Or.inl (by
        by_contra hn
        apply hz
        constructor
        · simpa only [mem_closedBall,dist_zero_right] using hzb
        · simpa only [mem_ball,dist_zero_right] using hn)
    · exact Or.inr (lt_of_not_ge hzb)
  obtain ⟨c,hc⟩ := radialGapBump_eventually_constant ha hab hnorm
  simpa only [laplacian_const,Pi.zero_apply] using (laplacian_congr_nhds hc).self_of_nhds

#print axioms radialGapBump_one_left
#print axioms radialGapBump_zero_right
#print axioms radialGapBump_eventually_constant
#print axioms radialGapBump_laplacian_zero_of_notmem_annulus

end Cantor.InverseSpectral.InfiniteAbel
