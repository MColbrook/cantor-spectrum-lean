module

public import Cantor.Operators.SmoothZeroTruncation

/-! # Quantitative bounds for the constructed smooth zero truncations -/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set
open scoped Topology ContDiff

theorem zeroTruncation_neg (epsilon t : ℝ) :
    zeroTruncation epsilon (-t)= -zeroTruncation epsilon t := by
  have h := intervalIntegral.integral_comp_neg
    (f := zeroTruncationSlope epsilon) (a := 0) (b := t)
  simp only [neg_zero] at h
  unfold zeroTruncation
  calc
    (∫s in (0 : ℝ)..(-t),zeroTruncationSlope epsilon s)=
        -(∫s in (-t)..0,zeroTruncationSlope epsilon s) := intervalIntegral.integral_symm (-t) 0
    _ = -(∫s in (0 : ℝ)..t,zeroTruncationSlope epsilon (-s)) := congrArg Neg.neg h.symm
    _ = _ := by simp only [zeroTruncationSlope,neg_sq]

theorem zeroTruncation_error_le_abs (epsilon t : ℝ) :
    |zeroTruncation epsilon t-t|≤|t| := by
  have hc := (contDiff_zeroTruncationSlope epsilon).continuous
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := 1) (f := fun s=>zeroTruncationSlope epsilon s-1)
    (fun s _=>by rw [Real.norm_eq_abs];exact abs_le.mpr ⟨by linarith [(zeroTruncationSlope_bounds epsilon s).1],by linarith [(zeroTruncationSlope_bounds epsilon s).2]⟩)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable (μ := volume) 0 t) intervalIntegrable_const,
    intervalIntegral.integral_const] at hnorm
  simpa only [zeroTruncation,smul_eq_mul,sub_zero,mul_one,one_mul,Real.norm_eq_abs] using hnorm

theorem zeroTruncation_error_le_of_nonneg {epsilon : ℝ} (hepsilon : 0<epsilon)
    {t : ℝ} (ht : 0≤t) : |zeroTruncation epsilon t-t|≤2*epsilon := by
  by_cases hsmall : t≤2*epsilon
  · exact (zeroTruncation_error_le_abs epsilon t).trans (by rwa [abs_of_nonneg ht])
  · have hc := (contDiff_zeroTruncationSlope epsilon).continuous
    have htail : (∫s in (2*epsilon)..t,zeroTruncationSlope epsilon s)=t-2*epsilon := by
      calc
        _ = ∫s in (2*epsilon)..t,(1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          have hs' : 2*epsilon≤s := (uIcc_of_le (le_of_not_ge hsmall) ▸ hs).1
          exact zeroTruncationSlope_eq_one hepsilon (hs'.trans (le_abs_self s))
        _ = _ := by simp
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (2*epsilon)) (hc.intervalIntegrable (μ := volume) (2*epsilon) t)
    rw [htail] at hadd
    have heq : zeroTruncation epsilon t-t=
        zeroTruncation epsilon (2*epsilon)-2*epsilon := by
      dsimp only [zeroTruncation]
      linarith
    rw [heq]
    exact (zeroTruncation_error_le_abs epsilon (2*epsilon)).trans
      (le_of_eq (abs_of_pos (by positivity)))

theorem zeroTruncation_error_le {epsilon : ℝ} (hepsilon : 0<epsilon) (t : ℝ) :
    |zeroTruncation epsilon t-t|≤2*epsilon := by
  by_cases ht : 0≤t
  · exact zeroTruncation_error_le_of_nonneg hepsilon ht
  · have h := zeroTruncation_error_le_of_nonneg hepsilon (neg_nonneg.mpr (le_of_not_ge ht))
    rw [zeroTruncation_neg] at h
    simpa only [neg_sub_neg,abs_sub_comm] using h

theorem zeroTruncation_sub_le {epsilon delta : ℝ} (hepsilon : 0<epsilon)
    (hle : epsilon≤delta) (t : ℝ) :
    |zeroTruncation epsilon t-zeroTruncation delta t|≤4*delta := by
  have hdelta : 0<delta := hepsilon.trans_le hle
  have h := abs_sub_le (zeroTruncation epsilon t) t (zeroTruncation delta t)
  rw [abs_sub_comm t (zeroTruncation delta t)] at h
  linarith [zeroTruncation_error_le hepsilon t,zeroTruncation_error_le hdelta t]

theorem zeroTruncationSlope_sub_bounds {epsilon delta : ℝ} (hepsilon : 0<epsilon)
    (hle : epsilon≤delta) (t : ℝ) :
    0≤zeroTruncationSlope epsilon t-zeroTruncationSlope delta t ∧
      zeroTruncationSlope epsilon t-zeroTruncationSlope delta t≤1 ∧
      (zeroTruncationSlope epsilon t-zeroTruncationSlope delta t)^2≤
        zeroTruncationSlope epsilon t-zeroTruncationSlope delta t := by
  have hlo := zeroTruncationSlope_mono_parameter hepsilon hle t
  have hε := zeroTruncationSlope_bounds epsilon t
  have hδ := zeroTruncationSlope_bounds delta t
  refine ⟨sub_nonneg.mpr hlo,by linarith,?_⟩
  have hprod : 0≤(zeroTruncationSlope epsilon t-zeroTruncationSlope delta t)*
      (1-(zeroTruncationSlope epsilon t-zeroTruncationSlope delta t)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

#print axioms zeroTruncation_neg
#print axioms zeroTruncation_error_le_abs
#print axioms zeroTruncation_error_le_of_nonneg
#print axioms zeroTruncation_error_le
#print axioms zeroTruncation_sub_le
#print axioms zeroTruncationSlope_sub_bounds

end Cantor.Operators

