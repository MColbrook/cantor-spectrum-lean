module

public import Cantor.MainAssembly.FiniteInverse
public import Cantor.MainAssembly.FinalAssembly
public import Cantor.InverseSpectral.Comb.Symmetric.OriginalCorrectedConstruction
public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.ActualSpectrum

/-! # All original inverse-spectral cases from the literal Abel injectivity proof

Finite and empty complementary-gap families are realized by the already
proved genuine finite inverse theorem. For an infinite family the original
assumptions construct actual corrected data, whose compact inverse-limit
potential already has the exact spectrum, pure AC, almost periodicity and
the original total-gap norm bound. This supporting assembly explicitly
retains the remaining literal Abel injectivity proof. It is not advertised
as an unconditional proof of Proposition 4.1 until that proof is supplied.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory Cantor.Operators Cantor.InverseSpectral.Comb
open Cantor.InverseSpectral.InfiniteAbel
open scoped BoundedContinuousFunction BigOperators

theorem inverse_spectral_realization_from_actual_abel_injectivity (E : Set ℝ)
    (hclosed : IsClosed E) (hmin : IsLeast E 0) (hunbounded : ¬BddAbove E)
    {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (hinjective : ∀d : OriginalCorrectedData E,
      Function.Injective (d.originalAbelMap hclosed hmin hunbounded)) :
    ∃w : ℝ→ᵇℝ,Cantor.BohrAlmostPeriodic w ∧ HasPurelyAbsolutelyContinuousSpectrum w ∧
      schrodingerSpectrum w=E ∧ ‖w‖≤∑'g : ComplementaryGap E,g.width := by
  classical
  cases finite_or_infinite (ComplementaryGap E) with
  | inl hfinite =>
      letI : Finite (ComplementaryGap E) := hfinite
      exact inverse_spectral_realization_of_finite_gaps E hclosed hmin hunbounded hkappa hden
  | inr hinfinite =>
      letI : Infinite (ComplementaryGap E) := hinfinite
      obtain ⟨d⟩ := exists_actual_corrected_data hclosed hmin hunbounded hkappa hden hgap
      obtain ⟨hAP,hnorm,hspectrum,hAC⟩ :=
        d.actual_inverse_spectral_conclusions hclosed hmin hunbounded (hinjective d) hgap
      exact ⟨d.originalPhysicalPotential hclosed hmin hunbounded (hinjective d),
        hAP,hAC,hspectrum,hnorm.le⟩

theorem inverse_realization_statement_from_actual_abel_injectivity
    (hinjective : ∀(E : Set ℝ) (d : OriginalCorrectedData E)
      (hclosed : IsClosed E) (hmin : IsLeast E 0) (hunbounded : ¬BddAbove E),
      Summable (fun g : ComplementaryGap E => g.width) →
      Function.Injective (d.originalAbelMap hclosed hmin hunbounded)) :
    InverseRealizationStatement := by
  intro E hclosed hmin hunbounded hhomogeneous hgap
  obtain ⟨kappa,hkappa,hden⟩ := hhomogeneous
  exact inverse_spectral_realization_from_actual_abel_injectivity E hclosed hmin hunbounded
    hkappa hden hgap (fun d => hinjective E d hclosed hmin hunbounded hgap)

#print axioms inverse_spectral_realization_from_actual_abel_injectivity
#print axioms inverse_realization_statement_from_actual_abel_injectivity

end Cantor.MainAssembly
