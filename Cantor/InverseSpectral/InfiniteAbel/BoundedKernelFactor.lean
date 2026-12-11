module

public import Cantor.InverseSpectral.InfiniteAbel.KernelFactorRaw
public import Cantor.InverseSpectral.InfiniteAbel.GreenExteriorBound

/-! # Genuine global bounds for every finite source factor modulus

The actual node Green potential is bounded in an exterior region. The
raw source formula there bounds its rational factor and exponential.
The globally continuous regularized modulus is bounded on the remaining
compact disc. No bounded-kernel or infinity-limit premise is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_upper_bound_of_continuous_exterior {H : ℂ→ℝ} (hc : Continuous H)
    {R M : ℝ} (hext : ∀z : ℂ,R≤‖z‖ → H z≤M) :
    ∃B : ℝ,0≤B ∧ ∀z,H z≤B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) (max R 0)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max (max B M) 0,le_max_right _ _,?_⟩
  intro z
  by_cases hz : ‖z‖≤max R 0
  · have hin : z∈closedBall (0 : ℂ) (max R 0) := by simpa only [mem_closedBall,dist_zero_right] using hz
    have hb : H z≤B := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB z hin)
    exact hb.trans ((le_max_left B M).trans (le_max_left _ _))
  · exact (hext z ((le_max_left R 0).trans (le_of_not_ge hz))).trans
      ((le_max_right B M).trans (le_max_left _ _))

theorem exists_bound_kernelFactorSquare {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
    (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀t∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (t-r) (t+r)))
    {c x : ℝ} (hc : (c : ℂ)∈(realCarrier E)ᶜ) (positive : Bool)
    (hc0 : 0≤c) (hx0 : 0≤x) :
    ∃B : ℝ,0≤B ∧ ∀z,kernelFactorSquare E D c x positive z≤B := by
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  obtain ⟨R0,Mx,hR0,hMx,hGx⟩ := exists_exterior_originalGreen_bound enum D labels ha hb hE hmin hk hden0 x
  let R : ℝ := max R0 (|c|+|x|+2)
  let N : ℝ := (c+1)/(x+1)
  have hN : 0≤N := by dsimp only [N];positivity
  apply exists_upper_bound_of_continuous_exterior
    (continuous_kernelFactorSquare (x := x) enum D labels ha hb hE hmin hU hk hk1 hden hc positive)
    (R := R) (M := N*(1+|c-x|)*Real.exp Mx)
  intro z hz
  have hcTri : ‖z‖≤‖z-(c : ℂ)‖+|c| := by
    simpa only [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (z-(c : ℂ)) (c : ℂ)
  have hxTri : ‖z‖≤‖z-(x : ℂ)‖+|x| := by
    simpa only [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (z-(x : ℂ)) (x : ℂ)
  have hLarge : |c|+|x|+2≤‖z‖ := (le_max_right _ _).trans hz
  have hnc : 1≤‖z-(c : ℂ)‖ := by linarith [abs_nonneg x]
  have hnx : 1≤‖z-(x : ℂ)‖ := by linarith [abs_nonneg c]
  have hnc0 : 0<‖z-(c : ℂ)‖ := by linarith
  have hnx0 : 0<‖z-(x : ℂ)‖ := by linarith
  have hzC : z≠(c : ℂ) := by intro heq;rw [heq,sub_self,norm_zero] at hnc;linarith
  have hzX : z≠(x : ℂ) := by intro heq;rw [heq,sub_self,norm_zero] at hnx;linarith
  have hratio : ‖z-(x : ℂ)‖/‖z-(c : ℂ)‖≤1+|c-x| := by
    have ht := norm_sub_le_norm_sub_add_norm_sub z (c : ℂ) (x : ℂ)
    have heq : ‖(c : ℂ)-(x : ℂ)‖=|c-x| := by rw [←ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [heq] at ht
    rw [div_le_iff₀ hnc0]
    nlinarith [abs_nonneg (c-x)]
  have hGc0 := originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 c z
  have hGx0 := originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 x z
  have hGxB := hGx z ((le_max_left _ _).trans hz)
  have hexp : -originalDenjoyGreen D c z+
      (if positive then -originalDenjoyGreen D x z else originalDenjoyGreen D x z)≤Mx := by
    cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith
  rw [kernelFactorSquare_eq_raw enum D labels ha hb hmin positive hzC hzX]
  change (N*‖z-(x : ℂ)‖/‖z-(c : ℂ)‖)*Real.exp _≤_
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hratio hN) (Real.exp_le_exp.mpr hexp)
    (Real.exp_pos _).le (mul_nonneg hN (by positivity))

#print axioms exists_upper_bound_of_continuous_exterior
#print axioms exists_bound_kernelFactorSquare

end Cantor.InverseSpectral.InfiniteAbel
