module

public import Cantor.InverseSpectral.Realization.FiniteWeylSolutions
public import Cantor.Operators.WeylGreenResolvent

/-! # The constructed finite-gap Weyl Green action is the actual resolvent

The genuine maximal H² domain and self-adjoint inverse theorem are reused
from `Cantor.Operators.WeylGreenResolvent`. Every ODE, nonzero Wronskian and
half-line L² premise is discharged by the constructed finite-gap solutions.
The canonical convention is `(z-H)⁻¹`; the Green action solves `(H-z)G=f`.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open MeasureTheory

variable {N : ℕ} (D : FiniteGapData N)

def finiteWeylGreenAction (z : ℂ) (f : ℝ → ℂ) : ℝ → ℂ :=
  Cantor.Operators.weylGreenAction (D.leftWeylSolution z) (D.leftWeylDerivative z)
    (D.rightWeylSolution z) (D.rightWeylDerivative z) f

/-- Actual `H² ⊂ L²` Schrödinger resolvent, for every continuous compact
forcing and its genuine L² representative. All finite spectral data and
Weyl solutions are constructed, rather than supplied as extra premises. -/
theorem finiteWeylGreenAction_eq_neg_resolvent_ae {z : ℂ} (hz : 0<z.im)
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (fL : Cantor.Operators.L2Space ℝ) (hfae : fL =ᵐ[volume] f) :
    (-(Cantor.Operators.schrodinger (D.finiteTracePotential (physicalDirection N))).resolvent z fL :
      Cantor.Operators.L2Space ℝ) =ᵐ[volume] D.finiteWeylGreenAction z f := by
  exact Cantor.Operators.weylGreenAction_eq_neg_resolvent_ae
    (D.finiteTracePotential (physicalDirection N)) hz.ne'
    (D.hasDerivAt_leftWeylSolution hz.ne') (D.hasDerivAt_leftWeylDerivative hz.ne')
    (D.hasDerivAt_rightWeylSolution hz.ne') (D.hasDerivAt_rightWeylDerivative hz.ne')
    (D.finiteWeylWronskian_ne_zero hz) (D.leftWeylSolution_memLp hz).1
    (D.rightWeylSolution_memLp hz).1 hf hfs fL hfae

#print axioms finiteWeylGreenAction_eq_neg_resolvent_ae

end Cantor.InverseSpectral.Realization.FiniteGapData
