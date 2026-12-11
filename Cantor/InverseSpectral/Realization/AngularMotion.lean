module

public import Cantor.InverseSpectral.Realization.Riccati
public import Cantor.InverseSpectral.Realization.AbelObservable

/-! # The Green numerator and its actual derivative as angular observables -/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open scoped BigOperators ContDiff Manifold

variable {N : ℕ} (D : FiniteGapData N)

theorem node_add_anglePeriod (theta : Fin N → ℝ) (n : Fin N → ℤ) (j : Fin N) :
    D.node j ((theta+D.anglePeriod n) j)=D.node j (theta j) :=
  (D.periodic_node j).zsmul (n j) (theta j)

theorem branchWeight_add_anglePeriod (theta : Fin N → ℝ) (n : Fin N → ℤ) (j : Fin N) :
    D.branchWeight j ((theta+D.anglePeriod n) j)=D.branchWeight j (theta j) :=
  (D.periodic_branchWeight j).zsmul (n j) (theta j)

theorem divisorDifference_add_anglePeriod (theta : Fin N → ℝ) (n : Fin N → ℤ) (j : Fin N) :
    D.divisorDifference (theta+D.anglePeriod n) j=D.divisorDifference theta j := by
  simp only [divisorDifference,D.node_add_anglePeriod]

theorem angleVelocity_add_anglePeriod (theta : Fin N → ℝ) (n : Fin N → ℤ) (j : Fin N) :
    D.angleVelocity (theta+D.anglePeriod n) j=D.angleVelocity theta j := by
  simp only [angleVelocity,D.branchWeight_add_anglePeriod,D.divisorDifference_add_anglePeriod]

theorem divisorVelocity_add_anglePeriod (theta : Fin N → ℝ) (n : Fin N → ℤ) (j : Fin N) :
    D.divisorVelocity (theta+D.anglePeriod n) j=D.divisorVelocity theta j := by
  have hs : Real.sin ((theta+D.anglePeriod n) j)=Real.sin (theta j) :=
    Real.sin_periodic.zsmul (n j) (theta j)
  simp only [divisorVelocity,hs,D.angleVelocity_add_anglePeriod]

theorem continuous_divisorVelocity (j : Fin N) : Continuous (fun theta => D.divisorVelocity theta j) := by
  have ha : Continuous (fun theta => D.angleVelocity theta j) :=
    (continuous_apply j).comp D.contDiff_angleVelocity.continuous
  exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_apply j))).div_const 2).mul ha

def angularGreenNumerator (z : ℂ) (theta : Fin N → ℝ) : ℂ :=
  ∏j : Fin N, (z-(D.node j (theta j) : ℂ))

def angularGreenNumeratorDerivative (z : ℂ) (theta : Fin N → ℝ) : ℂ :=
  ∑j : Fin N, (-(D.divisorVelocity theta j : ℂ)*
    ∏k∈Finset.univ.erase j, (z-(D.node k (theta k) : ℂ)))

theorem continuous_angularGreenNumerator (z : ℂ) : Continuous (D.angularGreenNumerator z) := by
  apply continuous_finsetProd
  intro j _
  exact continuous_const.sub (Complex.continuous_ofReal.comp
    ((D.continuous_node j).comp (continuous_apply j)))

theorem continuous_angularGreenNumeratorDerivative (z : ℂ) :
    Continuous (D.angularGreenNumeratorDerivative z) := by
  apply continuous_finsetSum
  intro j _
  apply (Complex.continuous_ofReal.comp (D.continuous_divisorVelocity j)).neg.mul
  apply continuous_finsetProd
  intro k _
  exact continuous_const.sub (Complex.continuous_ofReal.comp
    ((D.continuous_node k).comp (continuous_apply k)))

theorem angularGreenNumerator_ne_zero {z : ℂ} (hz : z.im≠0) (theta : Fin N → ℝ) :
    D.angularGreenNumerator z theta≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => complex_sub_ofReal_ne_zero hz _)

theorem angularGreenNumerator_add_anglePeriod (z : ℂ) (theta : Fin N → ℝ) (n : Fin N → ℤ) :
    D.angularGreenNumerator z (theta+D.anglePeriod n)=D.angularGreenNumerator z theta := by
  simp only [angularGreenNumerator,D.node_add_anglePeriod]

theorem angularGreenNumeratorDerivative_add_anglePeriod
    (z : ℂ) (theta : Fin N → ℝ) (n : Fin N → ℤ) :
    D.angularGreenNumeratorDerivative z (theta+D.anglePeriod n)=
      D.angularGreenNumeratorDerivative z theta := by
  simp only [angularGreenNumeratorDerivative,D.node_add_anglePeriod,D.divisorVelocity_add_anglePeriod]

theorem greenNumerator_eq_angular (z : ℂ) (x : ℝ) :
    D.greenNumerator z x=D.angularGreenNumerator z (D.angleOrbit x) :=
  D.greenNumerator_eq_prod z x

theorem greenNumeratorDerivative_eq_angular (z : ℂ) (x : ℝ) :
    D.greenNumeratorDerivative z x=D.angularGreenNumeratorDerivative z (D.angleOrbit x) := by
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin N)))
    (fun j _ => (hasDerivAt_const x z).sub (D.hasDerivAt_divisor x j).ofReal_comp)
  simp only [Pi.sub_apply] at hprod
  have hf : (fun y : ℝ => ∏j : Fin N, (z-(D.divisor y j : ℂ)))=D.greenNumerator z := by
    funext y
    exact (D.greenNumerator_eq_prod z y).symm
  rw [hf] at hprod
  have hu := (D.hasDerivAt_greenNumerator z x).unique hprod
  simpa only [zero_sub,smul_eq_mul,mul_comm,angularGreenNumeratorDerivative,divisor] using hu

#print axioms node_add_anglePeriod
#print axioms branchWeight_add_anglePeriod
#print axioms divisorDifference_add_anglePeriod
#print axioms angleVelocity_add_anglePeriod
#print axioms divisorVelocity_add_anglePeriod
#print axioms continuous_divisorVelocity
#print axioms continuous_angularGreenNumerator
#print axioms continuous_angularGreenNumeratorDerivative
#print axioms angularGreenNumerator_ne_zero
#print axioms angularGreenNumerator_add_anglePeriod
#print axioms angularGreenNumeratorDerivative_add_anglePeriod
#print axioms greenNumerator_eq_angular
#print axioms greenNumeratorDerivative_eq_angular

end Cantor.InverseSpectral.Realization.FiniteGapData
