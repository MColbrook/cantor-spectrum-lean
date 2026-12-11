module

public import Cantor.InverseSpectral.Realization.FiniteSlitBases
public import Cantor.InverseSpectral.Comb.Domain

/-! # Genuine finite comb data constructed from physical spectral gaps

Both slit positions and heights are actual values of the constructed,
zero/square-root-normalized spectral primitive. Their positivity, distinct
positions and finite height sum are proved, not supplied as map data.
The exact image theorem is a further obligation.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex

variable {N : ℕ} (D : FiniteGapData N)

def finiteCombData : Cantor.InverseSpectral.Comb.Data (Fin N) where
  position := D.finiteSlitBase
  height := D.finiteSlitHeight
  position_pos := D.finiteSlitBase_pos
  position_injective := D.finiteSlitBase_strictMono.injective
  height_nonneg := fun j => (D.finiteSlitHeight_pos j).le
  height_summable := (hasSum_fintype D.finiteSlitHeight).summable

theorem finiteBoundary_left_eq_comb (j : Fin N) :
    D.finiteQuasimomentumBoundary (D.left j)=(D.finiteCombData.position j : ℂ) :=
  D.finiteBoundary_left j

theorem finiteBoundary_right_eq_comb (j : Fin N) :
    D.finiteQuasimomentumBoundary (D.right j)=(D.finiteCombData.position j : ℂ) :=
  D.finiteBoundary_right j

theorem finiteBoundary_critical_eq_comb (j : Fin N) :
    D.finiteQuasimomentumBoundary (D.criticalRoot j)=
      (D.finiteCombData.position j : ℂ)+(D.finiteCombData.height j : ℂ)*I :=
  D.finiteBoundary_critical j

#print axioms finiteCombData
#print axioms finiteBoundary_left_eq_comb
#print axioms finiteBoundary_right_eq_comb
#print axioms finiteBoundary_critical_eq_comb

end Cantor.InverseSpectral.Realization.FiniteGapData
