module

public import Cantor.InverseSpectral.Realization.FiniteSC
public import Cantor.InverseSpectral.Realization.DivisorMotion
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Edge

/-! # Exact angular pullback of the actual finite SC boundary density

The actual critical polynomial and actual spectral curve determine the
canonical SC density. Pulling it back by the cosine gap parametrization
gives precisely the weighted critical polynomial, with the factor two
retained. This includes the critical root, where both sides vanish.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Set Polynomial TauCeti
open scoped BigOperators

theorem finite_prod_rpow_nonneg {ι : Type*} (S : Finset ι) (f : ι→ℝ)
    (hf : ∀ i∈S, 0≤f i) (r : ℝ) : (∏ i∈S,f i)^r=∏ i∈S,(f i)^r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

namespace Realization.FiniteGapData

variable {N : ℕ} (D : Realization.FiniteGapData N)

theorem criticalSCDensity_eq_curve (x : ℝ) :
    schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent x=
      |D.criticalPolynomial.eval x| * |D.curveValue x| ^(-(1/2:ℝ)) := by
  have hbase : schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent x=
      |x| ^(-(1/2:ℝ))*∏ j : Fin N,
        (|x-D.left j| ^(-(1/2:ℝ))* |x-D.criticalRoot j| * |x-D.right j| ^(-(1/2:ℝ))) := by
    simp [schwarzChristoffelDensity_def,Fintype.prod_option,Fintype.prod_prod_type,
      criticalPrevertex,criticalExponent,Fin.prod_univ_succ,Real.rpow_one]
    ring
  have hQ : |D.criticalPolynomial.eval x| =∏ j : Fin N, |x-D.criticalRoot j| := by
    rw [D.criticalPolynomial_eval_eq_prod,Finset.abs_prod]
  have hP : |D.curveValue x| =|x| *∏ j : Fin N, (|x-D.left j| * |x-D.right j|) := by
    rw [curveValue,abs_mul,Finset.abs_prod]
    simp_rw [abs_mul]
  have hj (j : Fin N) :
      |x-D.left j| ^(-(1/2:ℝ))* |x-D.criticalRoot j| * |x-D.right j| ^(-(1/2:ℝ))=
      |x-D.criticalRoot j| *(|x-D.left j| * |x-D.right j|)^(-(1/2:ℝ)) := by
    rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  rw [hbase,hQ,hP]
  simp_rw [hj]
  rw [Finset.prod_mul_distrib,Real.mul_rpow (abs_nonneg _)
    (Finset.prod_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))),
    finite_prod_rpow_nonneg _ _ (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  ring

theorem criticalSCDensity_eq_sqrt (x : ℝ) :
    schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent x=
      |D.criticalPolynomial.eval x| *(Real.sqrt |D.curveValue x|)⁻¹ := by
  rw [D.criticalSCDensity_eq_curve,Real.rpow_neg (abs_nonneg _),←Real.sqrt_eq_rpow]

theorem criticalSCDensity_node_pullback (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 Real.pi) :
    schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent (D.node j theta)*
      ((D.right j-D.left j)*Real.sin theta/2)=
      |D.criticalPolynomial.eval (D.node j theta)| *D.branchWeight j theta := by
  let d : ℝ := (D.right j-D.left j)*Real.sin theta/2
  have hd : 0<d := div_pos (mul_pos (sub_pos.mpr (D.width_pos j))
    (Real.sin_pos_of_pos_of_lt_pi htheta.1 htheta.2)) (by norm_num)
  have hB := D.branchDenominator_pos j theta
  have hcurve : D.curveValue (D.node j theta)= -(d^2*D.branchDenominator j theta) := by
    calc
      _= -((D.node j theta-D.left j)*(D.right j-D.node j theta))*
          D.branchDenominator j theta := by rw [D.curveValue_node];ring
      _= -(d^2*D.branchDenominator j theta) := by rw [D.endpoint_product_sin];dsimp [d];ring
  have habs : |D.curveValue (D.node j theta)| =d^2*D.branchDenominator j theta := by
    rw [hcurve,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) hB.le)]
  have hsqrt : Real.sqrt |D.curveValue (D.node j theta)| =
      d*Real.sqrt (D.branchDenominator j theta) := by
    rw [habs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le]
  rw [D.criticalSCDensity_eq_sqrt,hsqrt]
  change |D.criticalPolynomial.eval (D.node j theta)| *(d*Real.sqrt (D.branchDenominator j theta))⁻¹*d=
    |D.criticalPolynomial.eval (D.node j theta)| *(Real.sqrt (D.branchDenominator j theta))⁻¹
  field_simp [hd.ne',(Real.sqrt_pos.mpr hB).ne']

#print axioms criticalSCDensity_eq_curve
#print axioms criticalSCDensity_eq_sqrt
#print axioms criticalSCDensity_node_pullback

end Realization.FiniteGapData

end Cantor.InverseSpectral
