module

public import Cantor.InverseSpectral.Realization.Boundary.InfiniteMartin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Explicit positive-power Martin boundary decay

The proved geometric contraction is converted to a genuine real-power
estimate. The exponent is log(q)/log(1/8)>0 and the loss is exactly 1/q.
Applying the actual finite estimate before taking the proved Martin
supremum gives the corresponding original-set infinite estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped Topology BigOperators

def boundaryPowerExponent (q : ℝ) : ℝ := Real.log q/Real.log (1/8:ℝ)

theorem boundaryPowerExponent_pos {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) :
    0<boundaryPowerExponent q :=
  div_pos_of_neg_of_neg (Real.log_neg hq.1 hq.2) (Real.log_neg (by norm_num) (by norm_num))

theorem boundaryPowerExponent_identity {q : ℝ} (hq : 0<q) :
    (1/8:ℝ)^(boundaryPowerExponent q)=q := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/8)]
  have hl : Real.log (1/8:ℝ)≠0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  have heq : Real.log (1/8:ℝ)*boundaryPowerExponent q=Real.log q := by
    dsimp [boundaryPowerExponent]
    field_simp
  rw [heq,Real.exp_log hq]

theorem pow_eighth_rpow_boundaryPowerExponent {q : ℝ} (hq : 0<q) (n : ℕ) :
    (((1/8:ℝ)^n):ℝ)^(boundaryPowerExponent q)=q^n := by
  calc
    _ = ((1/8:ℝ)^(n:ℝ))^(boundaryPowerExponent q) := by rw [Real.rpow_natCast]
    _ = (1/8:ℝ)^((n:ℝ)*boundaryPowerExponent q) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = (1/8:ℝ)^(boundaryPowerExponent q*(n:ℝ)) := by rw [mul_comm]
    _ = ((1/8:ℝ)^(boundaryPowerExponent q))^(n:ℝ) := Real.rpow_mul (by norm_num) _ _
    _ = q^n := by rw [boundaryPowerExponent_identity hq,Real.rpow_natCast]

theorem le_power_of_geometric_decay {q r L m : ℝ} (hq : q∈Ioo (0:ℝ) 1)
    (hr : 0<r) (hr1 : r≤1) (hL : 0≤L)
    (hdecay : ∀n : ℕ,r≤(1/8:ℝ)^n → m≤L*q^n) :
    m≤(L/q)*r^(boundaryPowerExponent q) := by
  obtain ⟨n,hnlo,hnhi⟩ := exists_nat_pow_near_of_lt_one hr hr1
    (by norm_num : (0:ℝ)<1/8) (by norm_num : (1/8:ℝ)<1)
  have hpow : q^(n+1)≤r^(boundaryPowerExponent q) := by
    rw [←pow_eighth_rpow_boundaryPowerExponent hq.1]
    exact Real.rpow_le_rpow (by positivity) hnlo.le (boundaryPowerExponent_pos hq).le
  have hn : q^n≤r^(boundaryPowerExponent q)/q := (le_div_iff₀ hq.1).mpr (by
    simpa only [pow_succ,mul_comm] using hpow)
  calc
    m≤L*q^n := hdecay n hnhi
    _≤L*(r^(boundaryPowerExponent q)/q) := mul_le_mul_of_nonneg_left hn hL
    _=(L/q)*r^(boundaryPowerExponent q) := by ring

theorem infiniteMartin_original_boundary_power_decay {E : Set ℝ} (hE : IsClosed E)
    (hmin : IsLeast E 0) (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n)
    (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
    (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {c : ℝ} (hc : c∈E) {z : ℂ} (hz : ‖z-(c:ℂ)‖≤1) :
    infiniteMartin D z≤
      ((Real.sqrt (|c|+1)+1+G/2)/(1-Real.log 2/densityBarrierDenominator kappa))*
        ‖z-(c:ℂ)‖^(boundaryPowerExponent (1-Real.log 2/densityBarrierDenominator kappa)) := by
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator kappa
  have hq : q∈Ioo (0:ℝ) 1 := densityBarrier_contraction_mem_Ioo hk hk1
  have hG0 : 0≤G := by simpa using hG 0
  by_cases hz0 : ‖z-(c:ℂ)‖=0
  · have heq : z=(c:ℂ) := sub_eq_zero.mp (norm_eq_zero.mp hz0)
    rw [heq,infiniteMartin_zero_on_original enum D labels ha hb hmin ⟨by simp,hc⟩]
    rw [sub_self,norm_zero,Real.zero_rpow (boundaryPowerExponent_pos hq).ne',mul_zero]
  · apply le_power_of_geometric_decay hq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)) hz
      (by positivity)
    intro n hn
    apply ciSup_le
    intro k
    apply finiteMartin_original_boundary_geometric_decay hE (D k) (hG k)
      (labeled_prefix_bands_contains_original hmin enum D labels ha hb k) hk hk1 (hden c hc) n z
    simpa only [one_div,inv_pow] using hn

#print axioms boundaryPowerExponent_pos
#print axioms boundaryPowerExponent_identity
#print axioms pow_eighth_rpow_boundaryPowerExponent
#print axioms le_power_of_geometric_decay
#print axioms infiniteMartin_original_boundary_power_decay

end Cantor.InverseSpectral.Realization.Boundary
