module

public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit.TwoSidedTrace

/-! # Genuine common-disc logarithmic series for source sheet recovery

This upgrades the attributed pointwise GapTail estimate to a uniform
bound on one actual closed disc. The own-gap factor remains separate.
Actual Green logarithm budgets and the real log mean-value bound give
the continuous, absolutely normally convergent series used below.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def sheetOtherFactorLog (c x : ℕ→ℝ) (positive : ℕ→Bool) (k j : ℕ) (z : ℂ) : ℝ :=
  if j=k then 0 else Real.log ((c j+1)/(x j+1))+
    (Real.log ‖z-(x j:ℂ)‖-Real.log ‖z-(c j:ℂ)‖)-originalDenjoyGreen d.original (c j) z+
      (if positive j then -originalDenjoyGreen d.original (x j) z else originalDenjoyGreen d.original (x j) z)

include hE hmin hU

theorem exists_uniform_sheet_gap_log_series
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (k : ℕ) {y : ℝ} (hy : y∈(d.enumeration k).carrier)
    (c x : ℕ→ℝ) (positive : ℕ→Bool)
    (hc : ∀j,c j∈Icc (d.enumeration j).left (d.enumeration j).right)
    (hx : ∀j,x j∈Icc (d.enumeration j).left (d.enumeration j).right) :
    ∃r : ℝ,0<r ∧ closedBall (y:ℂ) r⊆(realCarrier E)ᶜ ∧
      ∃B : ℕ→ℝ,Summable B ∧
        (∀j,ContinuousOn (d.sheetOtherFactorLog c x positive k j) (closedBall (y:ℂ) r)) ∧
        (∀j,∀z∈closedBall (y:ℂ) r,‖d.sheetOtherFactorLog c x positive k j z‖≤B j) ∧
        ∀j,j≠k → ∀z∈closedBall (y:ℂ) r,
          kernelFactorSquare E d.original (c j) (x j) (positive j) z=
            Real.exp (d.sheetOtherFactorLog c x positive k j z) := by
  classical
  obtain ⟨delta,hd,hdisc,havoid⟩ := exists_gap_disc_avoiding_other_nodes (d.enumeration k) hy
  obtain ⟨R,hR,m,hm,hm0,hExt⟩ := d.exists_actual_summable_gap_log_extensions hE hmin hU k hy
  let r : ℝ := min (delta/4) (R/16)
  have hr : 0<r := lt_min (by positivity) (by positivity)
  have hrd : r≤delta/4 := min_le_left _ _
  have hrR : r≤R/16 := min_le_right _ _
  let S : Set ℂ := closedBall (y:ℂ) r
  have hSd : S⊆ball (y:ℂ) delta := by
    intro z hz
    have ht : dist z (y:ℂ)≤r := by simpa only [S,mem_closedBall] using hz
    change dist z (y:ℂ)<delta
    linarith
  have hSR : S⊆ball (y:ℂ) R := by
    intro z hz
    have ht : dist z (y:ℂ)≤r := by simpa only [S,mem_closedBall] using hz
    change dist z (y:ℂ)<R
    linarith
  have hSR8 : S⊆closedBall (y:ℂ) (R/8) := by
    intro z hz
    have ht : dist z (y:ℂ)≤r := by simpa only [S,mem_closedBall] using hz
    change dist z (y:ℂ)≤R/8
    linarith
  let q : ℝ := delta/2
  have hq : 0<q := by dsimp [q];positivity
  have hnorm (j : ℕ) (hj : j≠k) (p : ℝ)
      (hp : p∈Icc (d.enumeration j).left (d.enumeration j).right)
      (z : ℂ) (hz : z∈S) : q≤‖z-(p:ℂ)‖ := by
    have hne : d.enumeration j≠d.enumeration k := fun heq => hj (d.enumeration.injective heq)
    have hfar := havoid (d.enumeration j) hne p hp
    have hfar' : delta≤dist (y:ℂ) (p:ℂ) := by
      simpa only [mem_ball,not_lt,dist_comm] using hfar
    have ht := dist_triangle (y:ℂ) z (p:ℂ)
    have hz' : dist (y:ℂ) z≤r := by simpa only [S,mem_closedBall,dist_comm] using hz
    change delta/2≤‖z-(p:ℂ)‖
    rw [←dist_eq_norm]
    linarith
  have hGreenC (j : ℕ) (hj : j≠k) (p : ℝ)
      (hp : p∈Icc (d.enumeration j).left (d.enumeration j).right) :
      ContinuousOn (originalDenjoyGreen d.original p) S := by
    have hne : d.enumeration j≠d.enumeration k := fun heq => hj (d.enumeration.injective heq)
    have hh := harmonic_originalGreen_on_node_free_disc d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos
      (by simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 zero_lt_one)
      hdisc (havoid (d.enumeration j) hne p hp)
    exact fun z hz => (hh z (hSd hz)).1.continuousAt.continuousWithinAt
  have hGreenB (j : ℕ) (hj : j≠k) (p : ℝ)
      (hp : p∈Icc (d.enumeration j).left (d.enumeration j).right)
      (z : ℂ) (hz : z∈S) : |originalDenjoyGreen d.original p z|≤m j := by
    obtain ⟨A,hA,hAr,hEq,hAb⟩ := hExt j hj p hp
    calc
      _=|(A z).re| := by rw [hAr z (hSR hz),abs_neg]
      _≤‖A z‖ := Complex.abs_re_le_norm _
      _≤m j := hAb z (hSR8 hz)
  have hc0 (j : ℕ) : 0≤c j := (hmin.2 (d.enumeration j).left_mem).trans (hc j).1
  have hx0 (j : ℕ) : 0≤x j := (hmin.2 (d.enumeration j).left_mem).trans (hx j).1
  have hwidth (j : ℕ) : |c j-x j|≤(d.enumeration j).width := by
    rw [abs_le]
    dsimp only [ComplementaryGap.width]
    constructor <;> linarith [(hc j).1,(hc j).2,(hx j).1,(hx j).2]
  let B : ℕ→ℝ := fun j => (1+q⁻¹)*(d.enumeration j).width+2*m j
  have hswidth : Summable (fun j : ℕ => (d.enumeration j).width) := hgap.comp_injective d.enumeration.injective
  have hsB : Summable B := (hswidth.mul_left (1+q⁻¹)).add (hm.mul_left 2)
  refine ⟨r,hr,fun z hz => hdisc (hSd hz),B,hsB,?_,?_,?_⟩
  · intro j
    change ContinuousOn (fun z => d.sheetOtherFactorLog c x positive k j z) S
    by_cases hj : j=k
    · simp only [sheetOtherFactorLog,if_pos hj]
      exact continuousOn_const
    · have hlogC : ContinuousOn (fun z : ℂ => Real.log ‖z-(c j:ℂ)‖) S :=
        ((continuous_id.sub continuous_const).norm.continuousOn).log
          (fun z hz => ne_of_gt (hq.trans_le (hnorm j hj _ (hc j) z hz)))
      have hlogX : ContinuousOn (fun z : ℂ => Real.log ‖z-(x j:ℂ)‖) S :=
        ((continuous_id.sub continuous_const).norm.continuousOn).log
          (fun z hz => ne_of_gt (hq.trans_le (hnorm j hj _ (hx j) z hz)))
      have hGc := hGreenC j hj _ (hc j)
      have hGx := hGreenC j hj _ (hx j)
      cases hp : positive j
      · simpa only [sheetOtherFactorLog,if_neg hj,hp,Bool.false_eq_true,if_false,
          Pi.add_apply,Pi.sub_apply] using!
          ((continuousOn_const.add (hlogX.sub hlogC)).sub hGc).add hGx
      · simpa only [sheetOtherFactorLog,if_neg hj,hp,if_true,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] using!
          ((continuousOn_const.add (hlogX.sub hlogC)).sub hGc).add hGx.neg
  · intro j z hz
    by_cases hj : j=k
    · simp only [sheetOtherFactorLog,if_pos hj,norm_zero]
      exact add_nonneg (mul_nonneg (by positivity) (d.enumeration j).width_pos.le)
        (mul_nonneg (by norm_num) (hm0 j))
    · have hN := (abs_log_normalization_le (hc0 j) (hx0 j)).trans (hwidth j)
      have hQ := (abs_log_norm_sub_log_norm_le hq (hnorm j hj _ (hx j) z hz)
        (hnorm j hj _ (hc j) z hz)).trans
          (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using hwidth j) (inv_nonneg.mpr hq.le))
      have hC := hGreenB j hj _ (hc j) z hz
      have hX := hGreenB j hj _ (hx j) z hz
      have hS : |if positive j then -originalDenjoyGreen d.original (x j) z
          else originalDenjoyGreen d.original (x j) z|≤m j := by
        cases positive j <;> simpa only [Bool.false_eq_true,if_false,if_true,abs_neg] using hX
      simp only [sheetOtherFactorLog,if_neg hj,Real.norm_eq_abs]
      have h1 := norm_add_le (Real.log ((c j+1)/(x j+1)))
        (Real.log ‖z-(x j:ℂ)‖-Real.log ‖z-(c j:ℂ)‖)
      have h2 := norm_sub_le (Real.log ((c j+1)/(x j+1))+
        (Real.log ‖z-(x j:ℂ)‖-Real.log ‖z-(c j:ℂ)‖)) (originalDenjoyGreen d.original (c j) z)
      have h3 := norm_add_le (Real.log ((c j+1)/(x j+1))+
        (Real.log ‖z-(x j:ℂ)‖-Real.log ‖z-(c j:ℂ)‖)-originalDenjoyGreen d.original (c j) z)
        (if positive j then -originalDenjoyGreen d.original (x j) z else originalDenjoyGreen d.original (x j) z)
      simp only [Real.norm_eq_abs] at h1 h2 h3
      dsimp only [B]
      linarith
  · intro j hj z hz
    have hnC := hq.trans_le (hnorm j hj _ (hc j) z hz)
    have hnX := hq.trans_le (hnorm j hj _ (hx j) z hz)
    have hzc : z≠(c j:ℂ) := by intro heq;rw [heq,sub_self,norm_zero] at hnC;linarith
    have hzx : z≠(x j:ℂ) := by intro heq;rw [heq,sub_self,norm_zero] at hnX;linarith
    have hN : 0<(c j+1)/(x j+1) := div_pos (by linarith [hc0 j]) (by linarith [hx0 j])
    rw [kernelFactorSquare_eq_raw d.enumeration d.original d.labels d.original_left d.original_right hmin (positive j) hzc hzx]
    simp only [sheetOtherFactorLog,if_neg hj,Real.exp_add,Real.exp_sub,Real.exp_neg,
      Real.exp_log hN,Real.exp_log hnC,Real.exp_log hnX]
    ring

#print axioms exists_uniform_sheet_gap_log_series

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
