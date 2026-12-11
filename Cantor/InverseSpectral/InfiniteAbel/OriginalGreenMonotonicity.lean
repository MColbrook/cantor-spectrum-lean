module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenMajorant
public import Cantor.Operators.FiniteDenjoyGreenContinuity

/-! # Genuine finite Green monotonicity under actual spectral inclusion

The bounded-domain Perron kernels increase under actual domain inclusion.
Their proved cofinal exhaustion therefore gives monotonicity of the
genuine unbounded finite Green functions. This permits an actual original
Denjoy Green construction from finite filled-gap approximants.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators
open scoped Topology

theorem finiteDenjoyGreen_le_of_spectrum_subset {m n : ℕ}
    (D : FiniteGapData m) (F : FiniteGapData n) (hsub : F.finiteBands ⊆ D.finiteBands)
    {p : ℝ} (hp : (p : ℂ) ∈ D.unboundedDenjoyDomain) (z : ℂ) :
    D.finiteDenjoyGreen p z ≤ F.finiteDenjoyGreen p z := by
  classical
  have hdom : D.unboundedDenjoyDomain ⊆ F.unboundedDenjoyDomain :=
    fun w hw hwin => hw ⟨hwin.1, hsub hwin.2⟩
  have hpF := hdom hp
  apply ciSup_le
  intro l
  by_cases hz : z ∈ D.boundedDenjoyDomain (denjoyGreenRadius p l) ∧ z ≠ (p : ℂ)
  · rw [denjoyGreenStage, ite_eq_left hz]
    have hbounded : D.boundedDenjoyDomain (denjoyGreenRadius p l) ⊆
        F.boundedDenjoyDomain (denjoyGreenRadius p l) := fun w hw => ⟨hw.1, hdom hw.2⟩
    have hmono := perronGreen_mono (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _)
      (F.isOpen_boundedDenjoyDomain _) (F.isBounded_boundedDenjoyDomain _) hbounded
      (F.boundedDenjoyDomain_barriers _) (D.real_pole_mem_boundedDenjoy hp l) (subset_closure hz.1)
    exact hmono.trans (F.boundedGreen_le_finiteDenjoyGreen hpF
      (hbounded (D.real_pole_mem_boundedDenjoy hp l)) (hbounded hz.1) hz.2)
  · rw [denjoyGreenStage, ite_eq_right hz]
    exact F.finiteDenjoyGreen_nonneg hpF z

#print axioms finiteDenjoyGreen_le_of_spectrum_subset

end Cantor.InverseSpectral.Realization.FiniteGapData
