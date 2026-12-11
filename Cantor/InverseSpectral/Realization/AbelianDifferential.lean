module

public import Cantor.InverseSpectral.Realization.FiniteSC
public import Cantor.InverseSpectral.FiniteSCDensity
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Edge

/-! # Actual finite Abelian differentials for the physical-frequency bridge

The endpoint powers are the genuine principal hyperelliptic branch. The
critical-root exponents are zero, so these points introduce no singularity.
The polynomial, critical differential and positive physical boundary
density are identified exactly. This module does not assume or assert the
bilinear period identity, which is a subsequent integration obligation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set TauCeti UpperHalfPlane Polynomial
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def abelianExponent (_D : FiniteGapData N) : Option (Fin N × Fin 3)→ℝ
  | none => -1/2
  | some (_,i) => if i=1 then 0 else -1/2

def inverseCurveRoot (z : ℂ) : ℂ :=
  schwarzChristoffelIntegrand D.criticalPrevertex D.abelianExponent z

def abelianDifferential (i : ℕ) (z : ℂ) : ℂ := z^i*D.inverseCurveRoot z

def abelianPrimitive (i : ℕ) (z : ℂ) : ℂ := wedgeIntegral I z (D.abelianDifferential i)

theorem differentiableOn_inverseCurveRoot :
    DifferentiableOn ℂ D.inverseCurveRoot upperHalfPlaneSet :=
  differentiableOn_schwarzChristoffelIntegrand _ _

theorem inverseCurveRoot_ne_zero {z : ℂ} (hz : 0<z.im) : D.inverseCurveRoot z≠0 :=
  schwarzChristoffelIntegrand_ne_zero _ _ hz

theorem differentiableOn_abelianDifferential (i : ℕ) :
    DifferentiableOn ℂ (D.abelianDifferential i) upperHalfPlaneSet :=
  (differentiableOn_id.pow i).mul D.differentiableOn_inverseCurveRoot

theorem hasDerivAt_abelianPrimitive (i : ℕ) {z : ℂ} (hz : 0<z.im) :
    HasDerivAt (D.abelianPrimitive i) (D.abelianDifferential i z) z :=
  (D.differentiableOn_abelianDifferential i).hasDerivAt_wedgeIntegral_upperHalfPlane ⟨I,by simp⟩ hz

theorem inverseCurveRoot_eq_exp {z : ℂ} (hz : 0<z.im) :
    D.inverseCurveRoot z=Complex.exp (-Complex.log z/2-
      (∑j : Fin N, (Complex.log (z-(D.left j : ℂ))+Complex.log (z-(D.right j : ℂ))))/2) := by
  rw [inverseCurveRoot,schwarzChristoffelIntegrand_eq_exp_sum_log]
  · congr 1
    simp only [Fintype.sum_option,Fintype.sum_prod_type,criticalPrevertex,abelianExponent,
      Fin.sum_univ_succ]
    norm_num
    have hterm (j : Fin N) :
        -(Complex.log (z-(D.left j : ℂ))*(1/2))+
          -(Complex.log (z-(D.right j : ℂ))*(1/2))=
          -((Complex.log (z-(D.left j : ℂ))+Complex.log (z-(D.right j : ℂ)))/2) := by ring
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib,← Finset.sum_div]
    ring
  · intro u heq
    have him := congrArg Complex.im heq
    simp at him
    exact hz.ne' him

theorem criticalPolynomial_eval₂_eq_prod (z : ℂ) :
    D.criticalPolynomial.eval₂ Complex.ofRealHom z=∏j : Fin N, (z-(D.criticalRoot j : ℂ)) := by
  rw [D.criticalPolynomial_eq_prod]
  simp [Polynomial.eval₂_finsetProd]

theorem criticalDifferential_eq_polynomial_mul_inverseRoot {z : ℂ} (hz : 0<z.im) :
    D.criticalDifferential z=
      D.criticalPolynomial.eval₂ Complex.ofRealHom z*D.inverseCurveRoot z/2 := by
  have hne (j : Fin N) : z-(D.criticalRoot j : ℂ)≠0 := by
    intro heq
    have him := congrArg Complex.im heq
    simp at him
    exact hz.ne' him
  rw [criticalDifferential,D.inverseCurveRoot_eq_exp hz,D.criticalPolynomial_eval₂_eq_prod]
  congr 1
  have hsum : D.criticalDifferentialLog z=
      (∑j : Fin N, Complex.log (z-(D.criticalRoot j : ℂ)))+
        (-Complex.log z/2-
          (∑j : Fin N, (Complex.log (z-(D.left j : ℂ))+Complex.log (z-(D.right j : ℂ))))/2) := by
    rw [criticalDifferentialLog,Finset.sum_sub_distrib,← Finset.sum_div]
    ring
  rw [hsum,Complex.exp_add,Complex.exp_sum]
  simp_rw [Complex.exp_log (hne _)]

theorem abelianSCDensity_eq_curve (x : ℝ) :
    schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x=
      |D.curveValue x| ^(-(1/2 : ℝ)) := by
  have hbase : schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x=
      |x| ^(-(1/2 : ℝ))*∏j : Fin N,
        (|x-D.left j| ^(-(1/2 : ℝ))*|x-D.right j| ^(-(1/2 : ℝ))) := by
    simp [schwarzChristoffelDensity_def,Fintype.prod_option,Fintype.prod_prod_type,
      criticalPrevertex,abelianExponent,Fin.prod_univ_succ,sub_zero]
    ring
  have hP : |D.curveValue x|=|x| *∏j : Fin N, (|x-D.left j| * |x-D.right j|) := by
    rw [curveValue,abs_mul,Finset.abs_prod]
    simp_rw [abs_mul]
  rw [hbase,hP,Real.mul_rpow (abs_nonneg _)
    (Finset.prod_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))),
    Cantor.InverseSpectral.finite_prod_rpow_nonneg _ _
      (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  simp_rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem abelianSCDensity_node_pullback (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 Real.pi) :
    schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent (D.node j theta)*
      ((D.right j-D.left j)*Real.sin theta/2)=D.branchWeight j theta := by
  let d : ℝ := (D.right j-D.left j)*Real.sin theta/2
  have hd : 0<d := div_pos (mul_pos (sub_pos.mpr (D.width_pos j))
    (Real.sin_pos_of_pos_of_lt_pi htheta.1 htheta.2)) (by norm_num)
  have hB := D.branchDenominator_pos j theta
  have hcurve : D.curveValue (D.node j theta)= -(d^2*D.branchDenominator j theta) := by
    calc
      _ = -((D.node j theta-D.left j)*(D.right j-D.node j theta))*
          D.branchDenominator j theta := by rw [D.curveValue_node]; ring
      _ = -(d^2*D.branchDenominator j theta) := by rw [D.endpoint_product_sin]; dsimp [d]; ring
  have habs : |D.curveValue (D.node j theta)|=d^2*D.branchDenominator j theta := by
    rw [hcurve,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) hB.le)]
  have hsqrt : Real.sqrt |D.curveValue (D.node j theta)|=d*Real.sqrt (D.branchDenominator j theta) := by
    rw [habs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le]
  rw [D.abelianSCDensity_eq_curve,Real.rpow_neg (abs_nonneg _),← Real.sqrt_eq_rpow,hsqrt]
  change (d*Real.sqrt (D.branchDenominator j theta))⁻¹*d=(Real.sqrt (D.branchDenominator j theta))⁻¹
  field_simp [hd.ne',(Real.sqrt_pos.mpr hB).ne']

#print axioms differentiableOn_inverseCurveRoot
#print axioms inverseCurveRoot_ne_zero
#print axioms differentiableOn_abelianDifferential
#print axioms hasDerivAt_abelianPrimitive
#print axioms inverseCurveRoot_eq_exp
#print axioms criticalPolynomial_eval₂_eq_prod
#print axioms criticalDifferential_eq_polynomial_mul_inverseRoot
#print axioms abelianSCDensity_eq_curve
#print axioms abelianSCDensity_node_pullback

end Cantor.InverseSpectral.Realization.FiniteGapData
