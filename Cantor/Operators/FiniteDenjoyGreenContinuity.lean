module

public import Cantor.Operators.FiniteDenjoyGreenBoundary

/-! # Actual continuity of the exhausted Green function away from its pole -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteDenjoyGreen_eq_zero_on_carrier (p : ℝ) {z : ℂ} (hz : z∈D.complexFiniteBands) :
    D.finiteDenjoyGreen p z=0 := by
  classical
  have hzero : ∀n : ℕ,D.denjoyGreenStage p n z=0 := by
    intro n
    exact if_neg (fun h=>h.1.2 hz)
  dsimp only [finiteDenjoyGreen]
  simp_rw [hzero]
  simp

theorem continuousAt_finiteDenjoyGreen {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain)
    {z : ℂ} (hz : z≠(p:ℂ)) : ContinuousAt (D.finiteDenjoyGreen p) z := by
  by_cases hzE : z∈D.complexFiniteBands
  · rw [ContinuousAt,D.finiteDenjoyGreen_eq_zero_on_carrier p hzE]
    exact D.finiteDenjoyGreen_tendsto_zero hp hzE
  · exact (D.harmonicOnNhd_finiteDenjoyGreen hp z ⟨hzE,hz⟩).1.continuousAt

theorem continuousOn_finiteDenjoyGreen {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) :
    ContinuousOn (D.finiteDenjoyGreen p) {(p:ℂ)}ᶜ :=
  fun _ hz=>(D.continuousAt_finiteDenjoyGreen hp hz).continuousWithinAt

#print axioms finiteDenjoyGreen_eq_zero_on_carrier
#print axioms continuousAt_finiteDenjoyGreen
#print axioms continuousOn_finiteDenjoyGreen

end Cantor.InverseSpectral.Realization.FiniteGapData
