module

public import Cantor.InverseSpectral.Realization.FiniteAxisValues
public import Cantor.Operators.ConformalImageCriterion
public import Cantor.Operators.SquareRootAsymptotic

/-! # Genuine properness of the constructed finite spectral extension -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set UpperHalfPlane
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_finiteExtension_div_sqrt :
    Tendsto (fun z : ℂ => D.finiteQuasimomentumExtension z/z^((1/2 : ℝ) : ℂ))
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 1) := by
  apply D.tendsto_finiteQuasimomentum_div_sqrt.congr'
  filter_upwards [mem_inf_of_right (mem_principal_self upperHalfPlaneSet)] with z hz
  rw [D.finiteQuasimomentumExtension_eq hz]

theorem tendsto_finiteExtension_cobounded :
    Tendsto D.finiteQuasimomentumExtension (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (cobounded ℂ) :=
  Cantor.Operators.tendsto_cobounded_of_squareRoot_asymptotic D.tendsto_finiteExtension_div_sqrt

theorem finiteExtension_norm_proper :
    ∀R : ℝ, ∃S : ℝ, ∀z : ℂ, 0≤z.im → S≤‖z‖ → R≤‖D.finiteQuasimomentumExtension z‖ := by
  have hc : ContinuousOn D.finiteQuasimomentumExtension (closure upperHalfPlaneSet) := by
    simpa only [Complex.closure_setOfPred_lt_im] using D.continuousOn_finiteQuasimomentumExtension
  simpa only [Complex.closure_setOfPred_lt_im,Set.mem_setOf_eq] using
    Cantor.Operators.norm_proper_closure_of_norm_proper hc
      (Cantor.Operators.norm_proper_of_tendsto_cobounded D.tendsto_finiteExtension_cobounded)

theorem exists_finiteExtension_mem_comb :
    ∃z : ℂ, 0<z.im ∧ D.finiteQuasimomentumExtension z∈D.finiteCombData.domain :=
  Cantor.Operators.exists_mem_comb_of_squareRoot_asymptotic
    D.tendsto_finiteExtension_div_sqrt D.finiteCombData

#print axioms tendsto_finiteExtension_div_sqrt
#print axioms tendsto_finiteExtension_cobounded
#print axioms finiteExtension_norm_proper
#print axioms exists_finiteExtension_mem_comb

end Cantor.InverseSpectral.Realization.FiniteGapData
