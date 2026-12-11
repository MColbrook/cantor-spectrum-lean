module

public import Cantor.MainAssembly.OriginalInverseAssembly
public import Cantor.InverseSpectral.InfiniteAbel.ActualAbelInjectivity

/-! # The full original inverse-spectral realization theorem

The actual infinite Abel injectivity proof discharges the last input
of the genuine finite/empty/infinite case assembly. Only the original
closedness, minimum, unboundedness, positive homogeneous density and
summable physical complementary-gap widths are hypotheses. The
potential is an actual bounded continuous Bohr almost-periodic real
function. Its genuine H2-domain continuum Schroedinger operator has
exact spectrum E and purely absolutely continuous actual spectral
measures, with the original total-gap norm bound.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory Cantor.Operators Cantor.InverseSpectral.Comb
open Cantor.InverseSpectral.InfiniteAbel
open scoped BoundedContinuousFunction BigOperators

theorem inverse_spectral_realization (E : Set ℝ)
    (hclosed : IsClosed E) (hmin : IsLeast E 0) (hunbounded : ¬BddAbove E)
    {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) :
    ∃w : ℝ →ᵇ ℝ,Cantor.BohrAlmostPeriodic w ∧ HasPurelyAbsolutelyContinuousSpectrum w ∧
      schrodingerSpectrum w=E ∧ ‖w‖≤∑'g : ComplementaryGap E,g.width :=
  inverse_spectral_realization_from_actual_abel_injectivity E hclosed hmin hunbounded hkappa hden hgap
    (fun d=>d.injective_originalAbelMap hclosed hmin hunbounded hgap)

theorem inverse_realization_statement : InverseRealizationStatement := by
  intro E hclosed hmin hunbounded hhomogeneous hgap
  obtain ⟨kappa,hkappa,hden⟩ := hhomogeneous
  exact inverse_spectral_realization E hclosed hmin hunbounded hkappa hden hgap

#print axioms inverse_spectral_realization
#print axioms inverse_realization_statement

end Cantor.MainAssembly
