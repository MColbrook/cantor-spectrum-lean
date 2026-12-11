module

public import Cantor.InverseSpectral.Realization.FiniteSlitHeight

/-! # Constructed continuous closed-half-plane finite spectral map -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set UpperHalfPlane
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

def finiteQuasimomentumExtension : ℂ → ℂ :=
  extendFrom upperHalfPlaneSet D.finiteQuasimomentum

theorem finiteQuasimomentumExtension_eq {z : ℂ} (hz : 0<z.im) :
    D.finiteQuasimomentumExtension z=D.finiteQuasimomentum z := by
  apply extendFrom_extends
  · intro w hw
    exact (D.hasDerivAt_finiteQuasimomentum hw).continuousAt.continuousWithinAt
  · exact hz

theorem finiteQuasimomentumExtension_ofReal (x : ℝ) :
    D.finiteQuasimomentumExtension (x : ℂ)=D.finiteQuasimomentumBoundary x := by
  apply extendFrom_eq
  · rw [Complex.closure_setOfPred_lt_im]
    simp
  · exact D.tendsto_finiteQuasimomentum_boundary x

theorem continuousOn_finiteQuasimomentumExtension :
    ContinuousOn D.finiteQuasimomentumExtension {z : ℂ | 0≤z.im} := by
  apply continuousOn_extendFrom
  · intro z hz
    rwa [Complex.closure_setOfPred_lt_im]
  · intro z hz
    by_cases hzH : 0<z.im
    · refine ⟨D.finiteQuasimomentum z,?_⟩
      exact (D.hasDerivAt_finiteQuasimomentum hzH).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have hzim : z.im=0 := le_antisymm (not_lt.mp hzH) hz
      have heq : z=(z.re : ℂ) := Complex.ext (by simp) (by simp [hzim])
      rw [heq]
      exact ⟨D.finiteQuasimomentumBoundary z.re,D.tendsto_finiteQuasimomentum_boundary z.re⟩

theorem hasDerivAt_finiteQuasimomentumExtension {z : ℂ} (hz : 0<z.im) :
    HasDerivAt D.finiteQuasimomentumExtension (D.criticalDifferential z) z := by
  apply (D.hasDerivAt_finiteQuasimomentum hz).congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  exact D.finiteQuasimomentumExtension_eq hw

theorem finiteQuasimomentumExtension_injOn :
    InjOn D.finiteQuasimomentumExtension upperHalfPlaneSet := by
  intro z hz w hw heq
  rw [D.finiteQuasimomentumExtension_eq hz,D.finiteQuasimomentumExtension_eq hw] at heq
  exact D.finiteQuasimomentum_injOn hz hw heq

@[simp] theorem finiteQuasimomentumExtension_zero : D.finiteQuasimomentumExtension 0=0 := by
  simpa using D.finiteQuasimomentumExtension_ofReal 0

#print axioms finiteQuasimomentumExtension_eq
#print axioms finiteQuasimomentumExtension_ofReal
#print axioms continuousOn_finiteQuasimomentumExtension
#print axioms hasDerivAt_finiteQuasimomentumExtension
#print axioms finiteQuasimomentumExtension_injOn
#print axioms finiteQuasimomentumExtension_zero

end Cantor.InverseSpectral.Realization.FiniteGapData
