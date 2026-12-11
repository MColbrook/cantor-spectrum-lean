module

public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit.LogBounds
public import Cantor.InverseSpectral.InfiniteAbel.ActualGapLogBudget

/-! # Absolute convergence of actual modulus tails through a real gap

One original gap may contain the observation point and is retained as a
finite factor. Every other closed gap is uniformly separated from that
point. Summable physical widths control the rational logarithms, and
the previously constructed actual Green logarithms control both sheets.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem exists_summable_gap_factor_logs
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (k : ℕ) {y : ℝ} (hy : y∈(d.enumeration k).carrier)
    (c x : ℕ→ℝ) (positive : ℕ→Bool)
    (hc : ∀j,c j∈Icc (d.enumeration j).left (d.enumeration j).right)
    (hx : ∀j,x j∈Icc (d.enumeration j).left (d.enumeration j).right) :
    ∃L : ℕ→ℝ,Summable L ∧ L k=0 ∧
      ∀j,j≠k → kernelFactorSquare E d.original (c j) (x j) (positive j) (y : ℂ)=Real.exp (L j) := by
  classical
  obtain ⟨delta,hd,hdisc,havoid⟩ := exists_gap_disc_avoiding_other_nodes (d.enumeration k) hy
  obtain ⟨R,hR,m,hm,hm0,hExt⟩ := d.exists_actual_summable_gap_log_extensions hE hmin hU k hy
  have hnorm (j : ℕ) (hj : j≠k) (p : ℝ)
      (hp : p∈Icc (d.enumeration j).left (d.enumeration j).right) : delta≤‖(y : ℂ)-(p : ℂ)‖ := by
    have hne : d.enumeration j≠d.enumeration k := fun heq=>hj (d.enumeration.injective heq)
    have hn := havoid (d.enumeration j) hne p hp
    simpa only [mem_ball,dist_eq_norm,not_lt,norm_sub_rev] using hn
  have hGreen (j : ℕ) (hj : j≠k) (p : ℝ)
      (hp : p∈Icc (d.enumeration j).left (d.enumeration j).right) :
      |originalDenjoyGreen d.original p (y : ℂ)|≤m j := by
    obtain ⟨A,hA,hAr,hEq,hAb⟩ := hExt j hj p hp
    have hcenter : (y : ℂ)∈ball (y : ℂ) R := by simpa only [mem_ball,dist_self] using hR
    have hsmall : (y : ℂ)∈closedBall (y : ℂ) (R/8) := by simp only [mem_closedBall,dist_self];linarith
    calc
      _=|(A (y : ℂ)).re| := by rw [hAr _ hcenter,abs_neg]
      _≤‖A (y : ℂ)‖ := Complex.abs_re_le_norm _
      _≤m j := hAb _ hsmall
  have hc0 (j : ℕ) : 0≤c j := (hmin.2 (d.enumeration j).left_mem).trans (hc j).1
  have hx0 (j : ℕ) : 0≤x j := (hmin.2 (d.enumeration j).left_mem).trans (hx j).1
  have hwidth (j : ℕ) : |c j-x j|≤(d.enumeration j).width := by
    rw [abs_le]
    dsimp only [ComplementaryGap.width]
    constructor <;> linarith [(hc j).1,(hc j).2,(hx j).1,(hx j).2]
  let L : ℕ→ℝ := fun j=>if j=k then 0 else
    Real.log ((c j+1)/(x j+1))+
      (Real.log ‖(y : ℂ)-(x j : ℂ)‖-Real.log ‖(y : ℂ)-(c j : ℂ)‖)-
      originalDenjoyGreen d.original (c j) (y : ℂ)+
        (if positive j then -originalDenjoyGreen d.original (x j) (y : ℂ)
          else originalDenjoyGreen d.original (x j) (y : ℂ))
  have hB (j : ℕ) : ‖L j‖≤(1+delta⁻¹)*(d.enumeration j).width+2*m j := by
    by_cases hj : j=k
    · simp only [L,if_pos hj,norm_zero]
      exact add_nonneg (mul_nonneg (by positivity) (d.enumeration j).width_pos.le)
        (mul_nonneg (by norm_num) (hm0 j))
    · have hN := (abs_log_normalization_le (hc0 j) (hx0 j)).trans (hwidth j)
      have hQ := (abs_log_norm_sub_log_norm_le hd (hnorm j hj _ (hx j)) (hnorm j hj _ (hc j))).trans
        (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using hwidth j) (inv_nonneg.mpr hd.le))
      have hC := hGreen j hj _ (hc j)
      have hX := hGreen j hj _ (hx j)
      have hS : |if positive j then -originalDenjoyGreen d.original (x j) (y : ℂ)
          else originalDenjoyGreen d.original (x j) (y : ℂ)|≤m j := by
        cases positive j <;> simpa only [Bool.false_eq_true,if_false,if_true,abs_neg] using hX
      simp only [L,if_neg hj,Real.norm_eq_abs]
      have h1 := norm_add_le (Real.log ((c j+1)/(x j+1)))
        (Real.log ‖(y : ℂ)-(x j : ℂ)‖-Real.log ‖(y : ℂ)-(c j : ℂ)‖)
      have h2 := norm_sub_le (Real.log ((c j+1)/(x j+1))+
        (Real.log ‖(y : ℂ)-(x j : ℂ)‖-Real.log ‖(y : ℂ)-(c j : ℂ)‖))
        (originalDenjoyGreen d.original (c j) (y : ℂ))
      have h3 := norm_add_le (Real.log ((c j+1)/(x j+1))+
        (Real.log ‖(y : ℂ)-(x j : ℂ)‖-Real.log ‖(y : ℂ)-(c j : ℂ)‖)-
          originalDenjoyGreen d.original (c j) (y : ℂ))
        (if positive j then -originalDenjoyGreen d.original (x j) (y : ℂ)
          else originalDenjoyGreen d.original (x j) (y : ℂ))
      simp only [Real.norm_eq_abs] at h1 h2 h3
      linarith
  have hswidth : Summable (fun j : ℕ=>(d.enumeration j).width) := hgap.comp_injective d.enumeration.injective
  have hsB := (hswidth.mul_left (1+delta⁻¹)).add (hm.mul_left 2)
  refine ⟨L,hsB.of_norm_bounded hB,by simp only [L,if_pos rfl],?_⟩
  intro j hj
  have hnC := hd.trans_le (hnorm j hj _ (hc j))
  have hnX := hd.trans_le (hnorm j hj _ (hx j))
  have hzC : (y : ℂ)≠(c j : ℂ) := by intro heq;rw [heq,sub_self,norm_zero] at hnC;linarith
  have hzX : (y : ℂ)≠(x j : ℂ) := by intro heq;rw [heq,sub_self,norm_zero] at hnX;linarith
  have hN : 0<(c j+1)/(x j+1) := div_pos (by linarith [hc0 j]) (by linarith [hx0 j])
  rw [kernelFactorSquare_eq_raw d.enumeration d.original d.labels d.original_left d.original_right hmin (positive j) hzC hzX]
  simp only [L,if_neg hj,Real.exp_add,Real.exp_sub,Real.exp_neg,Real.exp_log hN,Real.exp_log hnC,Real.exp_log hnX]
  ring

theorem multipliable_kernelFactorSquare_in_gap
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (k : ℕ) {y : ℝ} (hy : y∈(d.enumeration k).carrier)
    (c x : ℕ→ℝ) (positive : ℕ→Bool)
    (hc : ∀j,c j∈Icc (d.enumeration j).left (d.enumeration j).right)
    (hx : ∀j,x j∈Icc (d.enumeration j).left (d.enumeration j).right) :
    Multipliable (fun j=>kernelFactorSquare E d.original (c j) (x j) (positive j) (y : ℂ)) := by
  obtain ⟨L,hL,hLk,heq⟩ := d.exists_summable_gap_factor_logs hE hmin hU hgap k hy c x positive hc hx
  exact multipliable_of_exp_except_one k hL hLk heq

#print axioms exists_summable_gap_factor_logs
#print axioms multipliable_kernelFactorSquare_in_gap

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
