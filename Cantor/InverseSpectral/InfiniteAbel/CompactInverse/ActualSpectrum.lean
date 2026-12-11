module

public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.ActualPotential
public import Cantor.InverseSpectral.InfiniteAbel.ActualCorrectedSpectrum

/-! # Exact original spectrum of the actual inverse-limit potential

The operator/set-convergence bridge proves spectrum equality from genuine
uniform physical-potential convergence, actual retained endpoint limits
and the original total-gap budget. No spectral-approximation or corrected
homogeneity premise is inserted. Literal Abel injectivity remains the
separate DCT input to this supporting assembly.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Filter Set
open Cantor.MainAssembly Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

variable {E : Set ℝ} (d : OriginalCorrectedData E)

theorem spectrum_originalPhysicalPotential (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (hinj : Function.Injective (d.originalAbelMap hE hmin hU))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    Cantor.Operators.schrodingerSpectrum (d.originalPhysicalPotential hE hmin hU hinj) = E :=
  d.spectrum_of_uniform_corrected_limit hE hmin hU hgap
    (d.tendsto_correctedPhysicalPotential hE hmin hU hinj hgap)

theorem actual_inverse_spectral_conclusions (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (hinj : Function.Injective (d.originalAbelMap hE hmin hU))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    Cantor.BohrAlmostPeriodic (d.originalPhysicalPotential hE hmin hU hinj) ∧
    ‖d.originalPhysicalPotential hE hmin hU hinj‖ = ∑' g : ComplementaryGap E, g.width ∧
    Cantor.Operators.schrodingerSpectrum (d.originalPhysicalPotential hE hmin hU hinj) = E ∧
    Cantor.Operators.HasPurelyAbsolutelyContinuousSpectrum
      (d.originalPhysicalPotential hE hmin hU hinj) :=
  ⟨d.bohrAlmostPeriodic_originalPhysicalPotential hE hmin hU hinj hgap,
    d.norm_originalPhysicalPotential_eq hE hmin hU hinj hgap,
    d.spectrum_originalPhysicalPotential hE hmin hU hinj hgap,
    d.pureAC_originalPhysicalPotential hE hmin hU hinj hgap⟩

#print axioms spectrum_originalPhysicalPotential
#print axioms actual_inverse_spectral_conclusions

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
