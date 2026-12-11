module

public import Cantor.InverseSpectral.Realization.CompactFlow
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Arbitrary-frequency finite-dimensional torus potentials

This instantiates the compact-flow proof with the genuine torus `(ℝ/ℤ)^N`.
There are no rational independence, Diophantine, or nonresonance assumptions
on the frequencies. Continuity of the observable is the only regularity used.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open scoped BoundedContinuousFunction

abbrev FiniteTorus (N : ℕ) := Fin N → AddCircle (1 : ℝ)

/-- The actual additive flow with arbitrary real frequencies, modulo one in
each coordinate. -/
noncomputable def finiteTorusFlow {N : ℕ} (omega : Fin N → ℝ) : ℝ →+ FiniteTorus N where
  toFun x j := ((omega j*x : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp only [mul_add, AddCircle.coe_add, Pi.add_apply]

theorem continuous_finiteTorusFlow {N : ℕ} (omega : Fin N → ℝ) :
    Continuous (finiteTorusFlow omega) := by
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id)

/-- Every continuous observable of an arbitrary-frequency finite torus flow
gives an actual bounded continuous real Bohr almost-periodic potential. -/
theorem bohrAlmostPeriodic_finiteTorusFlow {N : ℕ} (omega : Fin N → ℝ)
    (F : C(FiniteTorus N, ℝ)) :
    BohrAlmostPeriodic (compactFlowPotential (finiteTorusFlow omega)
      (continuous_finiteTorusFlow omega) (BoundedContinuousFunction.mkOfCompact F)) :=
  bohrAlmostPeriodic_compactFlow _ _ _

#print axioms continuous_finiteTorusFlow
#print axioms bohrAlmostPeriodic_finiteTorusFlow

end Cantor.InverseSpectral.Realization
