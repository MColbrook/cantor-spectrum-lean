module

public import Cantor.InverseSpectral.Realization.Boundary.FiniteMartin

/-! # The actual finite Martin value at a critical point is its slit height -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex

variable {N : ℕ} (D : FiniteGapData N)

theorem actual_finiteMartin_criticalRoot_eq_slitHeight (j : Fin N) :
    D.finiteMartin (D.criticalRoot j:ℂ)=D.finiteSlitHeight j := by
  rw [D.finiteMartin_eq_im (by simp),D.finiteQuasimomentumExtension_ofReal,D.finiteBoundary_critical]
  simp

#print axioms actual_finiteMartin_criticalRoot_eq_slitHeight

end Cantor.InverseSpectral.Realization.FiniteGapData
