module

public import Cantor.Operators.PeriodicMultiplicity
public import Cantor.Operators.EigenCompression

/-! The exact full L² eigenspace of the actual periodic operator is the
image of the actual periodic H² eigenspace. Consequently its genuine
operator-domain multiplicity is at most two, not merely a formal ODE count. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance periodicMultiplicityBridge_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

theorem periodicH2Eigenspace_finiteDimensional (V : C(AddCircle T, ℝ)) (energy : ℝ) :
    FiniteDimensional ℂ (periodicH2Eigenspace V energy) :=
  FiniteDimensional.of_injective _ (periodicH2CauchyData_injective_eigenspace V energy)

def periodicEigenfunctionInclusion (V : C(AddCircle T, ℝ)) (energy : ℝ) :
    periodicH2Eigenspace V energy →ₗ[ℂ] eigenKernel (periodicSchrodinger T V) (energy : ℂ) where
  toFun a := by
    have hdom : inclusion zero_le_two a.1 ∈ (periodicSchrodinger T V).domain :=
      (mem_periodicSchrodinger_domain_iff V _).mpr ⟨a.1, rfl⟩
    exact ⟨inclusion zero_le_two a.1, LinearPMap.mem_ker_subScalar_iff.mpr
      ⟨hdom, (periodicSchrodinger_apply_inclusion V a.1 hdom).trans
        ((mem_periodicH2Eigenspace_iff V energy a.1).mp a.2)⟩⟩
  map_add' a b := by apply Subtype.ext; exact map_add (inclusion zero_le_two) a.1 b.1
  map_smul' k a := by apply Subtype.ext; exact map_smul (inclusion zero_le_two) k a.1

theorem periodicEigenfunctionInclusion_surjective (V : C(AddCircle T, ℝ)) (energy : ℝ) :
    Function.Surjective (periodicEigenfunctionInclusion V energy) := by
  intro x
  obtain ⟨hdom, hxe⟩ := LinearPMap.mem_ker_subScalar_iff.mp x.2
  obtain ⟨a, ha⟩ := (mem_periodicSchrodinger_domain_iff V x.1).mp hdom
  have haDom : inclusion zero_le_two a ∈ (periodicSchrodinger T V).domain :=
    (mem_periodicSchrodinger_domain_iff V _).mpr ⟨a, rfl⟩
  have hpoint : (⟨inclusion zero_le_two a, haDom⟩ : (periodicSchrodinger T V).domain) =
      ⟨x.1, hdom⟩ := Subtype.ext ha
  have hae : a ∈ periodicH2Eigenspace V energy := by
    apply (mem_periodicH2Eigenspace_iff V energy a).mpr
    rw [← periodicSchrodinger_apply_inclusion V a haDom, hpoint, hxe, ← ha]
  exact ⟨⟨a, hae⟩, Subtype.ext ha⟩

theorem periodicSchrodinger_eigenKernel_finrank_le_two (V : C(AddCircle T, ℝ)) (energy : ℝ) :
    Module.finrank ℂ (eigenKernel (periodicSchrodinger T V) (energy : ℂ)) ≤ 2 := by
  haveI := periodicH2Eigenspace_finiteDimensional V energy
  exact (LinearMap.finrank_le_finrank_of_surjective
    (periodicEigenfunctionInclusion_surjective V energy)).trans
      (periodicH2Eigenspace_finrank_le_two V energy)

end Cantor.Operators

#print axioms Cantor.Operators.periodicSchrodinger_eigenKernel_finrank_le_two
