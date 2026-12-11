module

public import Cantor.InverseSpectral.Realization.FiniteWeylHardy
public import Cantor.InverseSpectral.Realization.ComplexFundamental

/-! # The actual finite Weyl solutions in the normalized fundamental basis -/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

def finiteCosine (z : ℂ) (x : ℝ) : ℂ :=
  ComplexFundamental.cosine (D.finiteTracePotential (physicalDirection N)) z x

def finiteSine (z : ℂ) (x : ℝ) : ℂ :=
  ComplexFundamental.sine (D.finiteTracePotential (physicalDirection N)) z x

theorem continuous_finiteCosine : Continuous (fun p : ℂ × ℝ => D.finiteCosine p.1 p.2) :=
  ComplexFundamental.continuous_cosine (D.finiteTracePotential (physicalDirection N)).continuous

theorem continuous_finiteSine : Continuous (fun p : ℂ × ℝ => D.finiteSine p.1 p.2) :=
  ComplexFundamental.continuous_sine (D.finiteTracePotential (physicalDirection N)).continuous

theorem finiteCosine_zero (z : ℂ) : D.finiteCosine z 0=1 := by
  simp [finiteCosine,ComplexFundamental.cosine,ComplexFundamental.flow]

theorem finiteSine_zero (z : ℂ) : D.finiteSine z 0=0 := by
  simp [finiteSine,ComplexFundamental.sine,ComplexFundamental.flow]

theorem rightWeylSolution_eq_fundamental {z : ℂ} (hz : 0<z.im) (x : ℝ) :
    D.rightWeylSolution z x=D.finiteCosine z x+D.initialWeylValue z*D.finiteSine z x := by
  have h := ComplexFundamental.solution_eq_cosine_add_sine
    (D.finiteTracePotential (physicalDirection N)).continuous
    (D.hasDerivAt_rightWeylSolution hz.ne') (D.hasDerivAt_rightWeylDerivative hz.ne') x
  simp only [D.rightWeylSolution_zero,rightWeylDerivative,
    Cantor.Operators.riccatiWeylDerivative_zero,D.rightWeylCoefficient_zero hz.ne',mul_one] at h
  simpa only [finiteCosine,finiteSine,mul_comm] using h

theorem leftWeylSolution_eq_fundamental {z : ℂ} (hz : 0<z.im) (x : ℝ) :
    D.leftWeylSolution z x=D.finiteCosine z x-D.initialWeylValue z*D.finiteSine z x := by
  have h := ComplexFundamental.solution_eq_cosine_add_sine
    (D.finiteTracePotential (physicalDirection N)).continuous
    (D.hasDerivAt_leftWeylSolution hz.ne') (D.hasDerivAt_leftWeylDerivative hz.ne') x
  simp only [D.leftWeylSolution_zero,leftWeylDerivative,
    Cantor.Operators.riccatiWeylDerivative_zero,D.leftWeylCoefficient_zero hz.ne',mul_one] at h
  simpa only [finiteCosine,finiteSine,mul_neg,neg_mul,sub_eq_add_neg,mul_comm] using h

#print axioms continuous_finiteCosine
#print axioms continuous_finiteSine
#print axioms finiteCosine_zero
#print axioms finiteSine_zero
#print axioms rightWeylSolution_eq_fundamental
#print axioms leftWeylSolution_eq_fundamental

end Cantor.InverseSpectral.Realization.FiniteGapData
