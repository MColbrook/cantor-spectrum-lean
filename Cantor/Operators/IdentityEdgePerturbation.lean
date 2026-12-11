module

public import Cantor.Operators.IdentityEdgeEigenfunctions
public import Cantor.Operators.LocalSplitting

/-! At genuine identity monodromy an arbitrarily small actual real
continuous multiplication potential has nonscalar compression to the full
actual eigenspace. The eigenfunctions and perturbation are constructed. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance identityEdgePerturbation_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

theorem exists_small_nonscalar_multiplication_at_identity
    (V : C(AddCircle T, ℝ)) (energy : ℝ)
    (hmon : Cantor.ThinSpectrum.realFundamental (fun x : ℝ => V x) energy T = 1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ W : C(AddCircle T, ℝ), ‖W‖ < epsilon ∧
      ¬∃ k : ℝ, ∀ x : eigenKernel (periodicSchrodinger T V) (energy : ℂ),
        eigenCompression (periodicSchrodinger T V) (periodicSchrodinger_isSelfAdjoint V)
          (energy : ℂ) (periodicPotentialOp W) x = (k : ℂ) • x := by
  obtain ⟨f, g, hf0, hg0, hfNe, hfEig, hgEig⟩ :=
    exists_real_eigenfunction_pair_of_identity_monodromy V energy hmon
  have hgzero : g 0 ≠ 0 := by rw [hg0]; norm_num
  obtain ⟨W, hWnorm, hW⟩ := exists_small_circle_separating_potential f g hf0 hgzero hepsilon
  have hgNe : g ≠ 0 := by intro h; apply hgzero; rw [h]; rfl
  let x : eigenKernel (periodicSchrodinger T V) (energy : ℂ) := ⟨realPeriodicClass f, hfEig⟩
  let y : eigenKernel (periodicSchrodinger T V) (energy : ℂ) := ⟨realPeriodicClass g, hgEig⟩
  refine ⟨W, hWnorm, ?_⟩
  exact eigenCompression_not_scalar_of_rayleigh_ne (periodicSchrodinger T V)
    (periodicSchrodinger_isSelfAdjoint V) (energy : ℂ) (periodicPotentialOp W) x y
    (realPeriodicClass_ne_zero f hfNe) (realPeriodicClass_ne_zero g hgNe) hW

end Cantor.Operators

#print axioms Cantor.Operators.exists_small_nonscalar_multiplication_at_identity
