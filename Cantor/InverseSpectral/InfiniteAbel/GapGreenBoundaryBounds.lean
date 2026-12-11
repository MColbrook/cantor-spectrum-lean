module

public import Cantor.InverseSpectral.InfiniteAbel.ActualGapLogBudget
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseGreenConjugation
public import Cantor.InverseSpectral.InfiniteAbel.ActualGapGreenLogJump

/-! # Genuine common two-sided bounds for the other-gap logarithms

The previously constructed full-disc upper continuation and its actual
conjugation identity control both original slit branches on the same
gap neighbourhood. The summable bound is independent of every node.
It is the bound needed for Tannery's theorem at a slit point.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def gapGreenLog (j : ℕ) (p : ℝ) (hp : p∈Icc (d.enumeration j).left (d.enumeration j).right)
    (z : ℂ) : ℂ :=
  negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos
    (by simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)) p
    ((hmin.2 (d.enumeration j).left_mem).trans hp.1) z

theorem gapGreenLog_conj (j : ℕ) (p : ℝ)
    (hp : p∈Icc (d.enumeration j).left (d.enumeration j).right)
    {z : ℂ} (hz : z∉realRay 0) :
    d.gapGreenLog hE hmin hU j p hp (conj z)=
      conj (d.gapGreenLog hE hmin hU j p hp z) :=
  d.negativeBaseGreenLog_conj hE hmin hU p _ hz

theorem exists_summable_two_sided_gapGreenLog_bound (k : ℕ) {x : ℝ}
    (hx : x∈(d.enumeration k).carrier) :
    ∃r : ℝ,0<r ∧ ∃m : ℕ→ℝ,Summable m ∧ (∀j,0≤m j) ∧
      ∀j : ℕ,j≠k → ∀p : ℝ,∀hp : p∈Icc (d.enumeration j).left (d.enumeration j).right,
      ∀z∈ball (x : ℂ) r,z.im≠0 → ‖d.gapGreenLog hE hmin hU j p hp z‖≤m j := by
  obtain ⟨R,hR,m,hm,hm0,hA⟩ := d.exists_actual_summable_gap_log_extensions hE hmin hU k hx
  refine ⟨R/8,by positivity,m,hm,hm0,?_⟩
  intro j hj p hp z hz hzi
  obtain ⟨A,hAn,hAr,hEq,hBound⟩ := hA j hj p hp
  have hsmall : R/8<R := by linarith
  have hZ : z∈ball (x : ℂ) R := ball_subset_ball hsmall.le hz
  by_cases hplus : 0<z.im
  · have heq : A z=d.gapGreenLog hE hmin hU j p hp z := hEq ⟨hZ,hplus⟩
    rw [←heq]
    exact hBound z (ball_subset_closedBall hz)
  · have hminus : z.im<0 := lt_of_le_of_ne (le_of_not_gt hplus) hzi
    have hcz : conj z∈ball (x : ℂ) (R/8) := by
      rw [mem_ball,dist_eq_norm]
      have heq : conj z-(x : ℂ)=conj (z-(x : ℂ)) := by simp only [map_sub,conj_ofReal]
      rw [heq,norm_conj]
      simpa only [mem_ball,dist_eq_norm] using hz
    have hcZ : conj z∈ball (x : ℂ) R := ball_subset_ball hsmall.le hcz
    have hcu : 0<(conj z).im := by simpa only [conj_im] using neg_pos.mpr hminus
    have hcut : conj z∉realRay 0 := fun h=>(ne_of_gt hcu) h.1
    have heq : A (conj z)=d.gapGreenLog hE hmin hU j p hp (conj z) := hEq ⟨hcZ,hcu⟩
    have hconj := d.gapGreenLog_conj hE hmin hU j p hp hcut
    simp only [conj_conj] at hconj
    rw [hconj,norm_conj,←heq]
    exact hBound (conj z) (ball_subset_closedBall hcz)

theorem exists_gapGreenLog_additive_jump (k j : ℕ) {p r : ℝ}
    (hp : p∈Icc (d.enumeration j).left (d.enumeration j).right)
    (hr : r∈(d.enumeration k).carrier) (hpr : p≠r) :
    ∃a b : ℂ,
      Tendsto (d.gapGreenLog hE hmin hU j p hp) (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto (d.gapGreenLog hE hmin hU j p hp) (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) ∧
      b-a=2*Real.pi*I*
        ((infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels
          d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one d.density k (p : ℂ) : ℂ)+
          (if p<r then (1 : ℝ) else 0)-1) :=
  exists_actual_gap_green_additive_jump d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density k
    ((hmin.2 (d.enumeration j).left_mem).trans hp.1) hr hpr

#print axioms gapGreenLog_conj
#print axioms exists_summable_two_sided_gapGreenLog_bound
#print axioms exists_gapGreenLog_additive_jump

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
