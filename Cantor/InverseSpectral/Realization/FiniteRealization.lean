module

public import Cantor.InverseSpectral.Realization.FinitePureAC
public import Cantor.Operators.FiniteBandInclusion

/-! # Unconditional realization of every actual finite positive gap family

This packages the constructed physical inverse-Abel potential, exact actual
H² Schrödinger spectrum, actual all-vector PVM pure AC, Bohr almost
periodicity, and the precise norm bound. It includes the empty gap family.
It is the finite case; the general homogeneous infinite-gap assertion
requires the corrected uniform approximation.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open scoped BoundedContinuousFunction BigOperators

theorem exists_actual_finite_realization {N : ℕ} (D : FiniteGapData N) :
    ∃ V : ℝ →ᵇ ℝ, Cantor.BohrAlmostPeriodic V ∧
      Cantor.Operators.schrodingerSpectrum V=D.finiteBands ∧
      Cantor.Operators.HasPurelyAbsolutelyContinuousSpectrum V ∧
      ‖V‖≤∑j : Fin N, (D.right j-D.left j) := by
  refine ⟨D.finiteTracePotential (physicalDirection N),
    D.bohrAlmostPeriodic_finiteTracePotential _,
    D.finiteTracePotential_spectrum_eq_finiteBands,
    D.finiteTracePotential_hasPurelyAbsolutelyContinuousSpectrum,
    D.norm_finiteTracePotential_le _⟩

#print axioms exists_actual_finite_realization

end Cantor.InverseSpectral.Realization.FiniteGapData
