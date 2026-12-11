module

public import Cantor.InverseSpectral.InfiniteAbel.GapGreenLogContinuation
public import Cantor.InverseSpectral.InfiniteAbel.DiscUpperControl
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseDivisorBudget

/-! # Genuine common summable bounds after continuation across a gap

Every other-gap node has an actual full-disc logarithm extending its
normalized slit branch. The common upper value, the checked universal
disc estimate and genuine Martin height budget give one summable
majorant, uniform over every node and divisor angle. No corrected-set
homogeneity or supplied analytic continuation bound is required.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_summable_gap_log_extensions (k : ℕ) {x : ℝ}
    (hx : x∈(d.enumeration k).carrier) :
    ∃R : ℝ,0<R ∧ ∃m : ℕ→ℝ,Summable m ∧ (∀j,0≤m j) ∧
      ∀j : ℕ,j≠k → ∀p : ℝ,∀hp : p∈Icc (d.enumeration j).left (d.enumeration j).right,
      ∃A : ℂ→ℂ,AnalyticOnNhd ℂ A (ball (x : ℂ) R) ∧
        (∀z∈ball (x : ℂ) R,(A z).re= -originalDenjoyGreen d.original p z) ∧
        EqOn A (negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
          hE hmin hU d.densityConstant_pos
          (by simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)) p
          ((hmin.2 (d.enumeration j).left_mem).trans hp.1)) (ball (x : ℂ) R∩upperHalfPlaneSet) ∧
        ∀z∈closedBall (x : ℂ) (R/8),‖A z‖≤m j := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  obtain ⟨R,hR,hdisc,havoid⟩ := exists_gap_disc_avoiding_other_nodes (d.enumeration k) hx
  let z0 : ℂ := (x : ℂ)+(R/4 : ℝ)*I
  have hz0norm : ‖z0-(x : ℂ)‖=R/4 := by
    have heq : z0-(x : ℂ)=(R/4 : ℝ)*I := by dsimp only [z0];ring
    rw [heq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<R/4)]
  have hz0 : z0∈ball (x : ℂ) R∩upperHalfPlaneSet := by
    constructor
    · rw [mem_ball,dist_eq_norm,hz0norm];linarith
    · change 0<z0.im
      simp only [z0,add_im,ofReal_im,zero_add,mul_I_im,ofReal_re]
      linarith
  have hCut {z : ℂ} (hz : z∈upperHalfPlaneSet) : z∉realRay 0 := fun h=>(ne_of_gt hz) h.1
  obtain ⟨C,hC,hCb⟩ := exists_compact_negativeBaseGreenLog_bound d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin hU d.densityConstant_pos hden0
    (isCompact_singleton : IsCompact ({z0}:Set ℂ)) (by intro z hz;rcases hz with rfl;exact hCut hz0.2)
  have hs := (summable_actual_limiting_slit_heights d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density d.original_budget
    d.original_subsequence_strictMono d.critical_convergence).1
  let m : ℕ→ℝ := fun j=>(8*C)*(4*infiniteMartin d.original (d.critical j : ℂ))
  refine ⟨R,hR,m,(hs.mul_left 4).mul_left (8*C),?_,?_⟩
  · intro j
    exact mul_nonneg (mul_nonneg (by norm_num) hC)
      (mul_nonneg (by norm_num) (infiniteMartin_nonneg d.original d.original_budget _))
  · intro j hj p hp
    have hp0 : 0≤p := (hmin.2 (d.enumeration j).left_mem).trans hp.1
    have hne : d.enumeration j≠d.enumeration k := fun heq=>hj (d.enumeration.injective heq)
    have hG := harmonic_originalGreen_on_node_free_disc d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos hden0 hdisc (havoid (d.enumeration j) hne p hp)
    have hL := negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos hden0 p hp0
    obtain ⟨A,hA,hAr,hA0,hEq⟩ := exists_matching_disc_greenLog hG
      (fun z hz=>hL.1 z (hCut hz.2)) (fun z hz=>hL.2.1 z (hCut hz.2)) hz0
    refine ⟨A,hA,hAr,hEq,?_⟩
    intro z hz
    have hz' : ‖z-(x : ℂ)‖≤R/8 := by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hb := disc_norm_le_eight_upper_value hR hA
      (fun w hw=>by rw [hAr w hw];exact neg_nonpos.mpr (originalDenjoyGreen_nonneg d.enumeration d.original d.labels
        d.original_left d.original_right hE hmin d.densityConstant_pos hden0 p w)) hz0norm.le hz'
    have hcenter := hCb p hp0 z0 (by simp)
    rw [← hA0] at hcenter
    have hbudget := negative_base_green_divisor_gap_bound d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density d.original_budget
      d.original_subsequence_strictMono d.critical_convergence j hp
    calc
      ‖A z‖≤8*‖A z0‖ := hb
      _≤8*(C*originalDenjoyGreen d.original p (-1)) := mul_le_mul_of_nonneg_left hcenter (by norm_num)
      _≤8*(C*(4*infiniteMartin d.original (d.critical j : ℂ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbudget hC) (by norm_num)
      _=m j := by dsimp only [m];ring

#print axioms exists_actual_summable_gap_log_extensions

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
