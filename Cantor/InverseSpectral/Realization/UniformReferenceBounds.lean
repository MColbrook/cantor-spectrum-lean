module

public import Cantor.InverseSpectral.Realization.FinitePureAC

/-! # Quantitative bounds for the actual initial references

The centre values depend only on the total finite-gap length. Together
with the genuine quadrant majorant, these provide uniform Hardy constants
for finite approximants with a common total-gap budget.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Metric Set
open scoped BigOperators

theorem sectorMajorant_le_norm_rpow (U : ℂ → ℂ) (w : ℂ) :
    sectorMajorant U w≤2*‖Complex.exp (U w)‖^(4/3 : ℝ) := by
  have hre : (((4/3 : ℂ)*U w-(Real.pi/3 : ℂ)*I)).re=(4/3 : ℝ)*(U w).re := by simp
  have hn : ‖Complex.exp ((4/3 : ℂ)*U w-(Real.pi/3 : ℂ)*I)‖=
      ‖Complex.exp (U w)‖^(4/3 : ℝ) := by
    rw [Complex.norm_exp,hre,Complex.norm_exp,
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring
  exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)).trans_eq (by rw [hn])

theorem circleAverage_norm_quadrant_le_center {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀w∈ball (0 : ℂ) 1, 0<(F w).re)
    (him : ∀w∈ball (0 : ℂ) 1, 0≤(F w).im)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Real.circleAverage (fun w => ‖F w‖^(4/3 : ℝ)) 0 r≤2*‖F 0‖^(4/3 : ℝ) := by
  have hn : F 0≠0 := by
    intro hz
    have h := hre 0 (by simp)
    simpa [hz] using h
  have h := (circleAverage_norm_quadrant_rpow_le hF hre him hr0 hr1).trans
    (sectorMajorant_le_norm_rpow (fun w => Complex.log (F w)) 0)
  simpa only [Complex.exp_log hn] using h

theorem circleAverage_norm_rotated_quadrant_le_center {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (kappa : ℂ) (hkappa : ‖kappa‖=1)
    (hre : ∀w∈ball (0 : ℂ) 1, 0<(kappa*F w).re)
    (him : ∀w∈ball (0 : ℂ) 1, 0≤(kappa*F w).im)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Real.circleAverage (fun w => ‖F w‖^(4/3 : ℝ)) 0 r≤2*‖F 0‖^(4/3 : ℝ) := by
  simpa only [norm_mul,hkappa,one_mul] using
    circleAverage_norm_quadrant_le_center (hF.const_mul kappa) hre him hr0 hr1

theorem norm_I_sub_real_sq (a : ℝ) : ‖I-(a : ℂ)‖^2=a^2+1 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

theorem one_le_norm_I_sub_real (a : ℝ) : 1≤‖I-(a : ℂ)‖ := by
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ)≤1) (norm_nonneg _)).mp
  rw [norm_I_sub_real_sq]
  nlinarith [sq_nonneg a]

theorem norm_I_endpoint_ratio_lower {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    1≤‖(I-(b : ℂ))/(I-(a : ℂ))‖ := by
  rw [norm_div]
  apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_norm_I_sub_real a))).mpr
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_I_sub_real_sq,norm_I_sub_real_sq]
  have hs : a^2≤b^2 := (sq_le_sq₀ ha (ha.trans hab)).mpr hab
  linarith

theorem norm_I_endpoint_ratio_upper {a b : ℝ} (hab : a≤b) :
    ‖(I-(b : ℂ))/(I-(a : ℂ))‖≤Real.exp (b-a) := by
  have hd := one_le_norm_I_sub_real a
  have hdpos : 0<‖I-(a : ℂ)‖ := lt_of_lt_of_le zero_lt_one hd
  have hdiff : 0≤b-a := sub_nonneg.mpr hab
  have hident : I-(b : ℂ)=(I-(a : ℂ))-((b-a : ℝ) : ℂ) := by push_cast;ring
  have htri : ‖I-(b : ℂ)‖≤‖I-(a : ℂ)‖+(b-a) := by
    rw [hident]
    exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_real,Real.norm_of_nonneg hdiff])
  rw [norm_div]
  apply le_trans _ (by simpa [add_comm] using Real.add_one_le_exp (b-a))
  apply (div_le_iff₀ hdpos).mpr
  nlinarith [mul_nonneg hdiff (sub_nonneg.mpr hd)]

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem initialRational_I_norm_bounds :
    1≤‖D.initialRational I‖ ∧
      ‖D.initialRational I‖≤Real.exp (∑j : Fin N, (D.right j-D.left j)) := by
  have heq : ‖D.initialRational I‖=
      ∏j : Fin N, ‖(I-(D.right j : ℂ))/(I-(D.left j : ℂ))‖ := by
    rw [D.initialRational_eq_prod (z:=I) (by simp),norm_mul,norm_prod,Complex.norm_I,one_mul]
  rw [heq]
  constructor
  · have hprod : (∏j : Fin N, (1 : ℝ))≤
        ∏j : Fin N, ‖(I-(D.right j : ℂ))/(I-(D.left j : ℂ))‖ :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ =>
        norm_I_endpoint_ratio_lower (D.left_pos j).le (D.width_pos j).le)
    simpa using hprod
  · rw [Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j _
    exact norm_I_endpoint_ratio_upper (D.width_pos j).le

theorem initialWeylValue_I_norm_sq : ‖D.initialWeylValue I‖^2=‖D.initialRational I‖ := by
  have h : (D.initialWeylValue I)^2 = -D.initialRational I :=
    positiveWeylRoot_sq (D.initialRational_ne_zero (z:=I) (by simp))
  have hn := congrArg norm h
  simpa only [norm_pow,norm_neg] using hn

theorem initialWeylValue_I_norm_bounds (G : ℝ)
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) :
    1≤‖D.initialWeylValue I‖ ∧ ‖D.initialWeylValue I‖≤Real.exp (G/2) := by
  constructor
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ)≤1) (norm_nonneg _)).mp
    simpa only [one_pow,D.initialWeylValue_I_norm_sq] using D.initialRational_I_norm_bounds.1
  · apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [D.initialWeylValue_I_norm_sq]
    calc
      _ ≤ Real.exp (∑j : Fin N, (D.right j-D.left j)) := D.initialRational_I_norm_bounds.2
      _ ≤ Real.exp G := Real.exp_le_exp.mpr hG
      _ = (Real.exp (G/2))^2 := by rw [pow_two,← Real.exp_add];congr 1;ring

theorem initialGreenValue_I_norm_le_half : ‖D.initialGreenValue I‖≤1/2 := by
  have hm := (D.initialWeylValue_I_norm_bounds (∑j : Fin N, (D.right j-D.left j)) le_rfl).1
  have hn : ‖D.initialGreenValue I‖=1/(2*‖D.initialWeylValue I‖) := by
    norm_num [initialGreenValue,norm_div,norm_mul]
  rw [hn]
  apply (div_le_div_iff₀ (by linarith : 0<2*‖D.initialWeylValue I‖) (by norm_num : (0 : ℝ)<2)).mpr
  linarith

#print axioms initialRational_I_norm_bounds
#print axioms initialWeylValue_I_norm_sq
#print axioms initialWeylValue_I_norm_bounds
#print axioms initialGreenValue_I_norm_le_half

end FiniteGapData

#print axioms sectorMajorant_le_norm_rpow
#print axioms circleAverage_norm_quadrant_le_center
#print axioms circleAverage_norm_rotated_quadrant_le_center
#print axioms norm_I_sub_real_sq
#print axioms one_le_norm_I_sub_real
#print axioms norm_I_endpoint_ratio_lower
#print axioms norm_I_endpoint_ratio_upper

end Cantor.InverseSpectral.Realization
