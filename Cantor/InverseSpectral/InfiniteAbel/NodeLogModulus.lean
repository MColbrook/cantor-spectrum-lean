module

public import Cantor.InverseSpectral.InfiniteAbel.NormalizedNodeLog

/-! # Exact norms of the literal normalized node and half-sum factors -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set
open Cantor.Operators

theorem norm_exp_normalizedNodeLog {x c : ℝ} (hx : 0≤x) (hc : 0≤c) {z : ℂ}
    (hz : z∉realRay 0) :
    ‖Complex.exp (normalizedNodeLog x c z)‖=
      ((c+1)/(x+1))*‖z-(x : ℂ)‖/‖z-(c : ℂ)‖ := by
  have hC : (c : ℂ)+1=((c+1 : ℝ) : ℂ) := by simp
  have hX : (x : ℂ)+1=((x+1 : ℝ) : ℂ) := by simp
  rw [exp_normalizedNodeLog hx hc hz,norm_mul,norm_div,norm_div,
    hC,hX,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0<c+1),abs_of_pos (by linarith : 0<x+1),
    norm_sub_rev (x : ℂ) z,norm_sub_rev (c : ℂ) z]
  ring

theorem exp_half_sum_norm_sq (a b c : ℂ) :
    ‖Complex.exp ((a+b+c)/2)‖^2=‖Complex.exp a‖*‖Complex.exp b‖*‖Complex.exp c‖ := by
  have h : Complex.exp ((a+b+c)/2)^2=Complex.exp a*Complex.exp b*Complex.exp c := by
    rw [←Complex.exp_nat_mul,←Complex.exp_add,←Complex.exp_add]
    congr 1
    ring
  simpa only [norm_pow,norm_mul] using congrArg norm h

#print axioms norm_exp_normalizedNodeLog
#print axioms exp_half_sum_norm_sq

end Cantor.InverseSpectral.InfiniteAbel
