module

public import Cantor.Operators.PeriodicClassical
public import Cantor.Operators.CanonicalSpectrumBridge
public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum

/-!
# The actual periodic spectrum consists of actual H² eigenfunctions

The compact embedding H²→L² and the already proved self-adjoint realization
identify every spectral point with a genuine eigenvector. This is the actual
operator spectrum, with the exact differential domain, before its subsequent
identification with a monodromy trace condition.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance periodicSpectrum_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

/-- The actual periodic differential operator as a bounded map H²→L². -/
def periodicH2Operator (V : C(AddCircle T, ℝ)) : CircleSobolev 2 ℂ →L[ℂ] PeriodicL2 :=
  laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) +
    periodicPotentialOp V ∘L inclusion zero_le_two

@[simp] theorem periodicH2Operator_apply (V : C(AddCircle T, ℝ))
    (a : CircleSobolev 2 ℂ) :
    periodicH2Operator V a = periodicH2SchrodingerAction V a := rfl

/-- Equality with the common-domain realization includes equality of the
actual operator domains and actions. -/
theorem periodicSchrodinger_eq_domainOperator (V : C(AddCircle T, ℝ)) :
    periodicSchrodinger T V =
      (inclusion (E := ℂ) zero_le_two).toLinearMap.domainOperator
        (periodicH2Operator V).toLinearMap (inclusion_injective zero_le_two) := by
  have hdom : (periodicSchrodinger T V).domain =
      ((inclusion (E := ℂ) zero_le_two).toLinearMap.domainOperator
        (periodicH2Operator V).toLinearMap (inclusion_injective zero_le_two)).domain := by
    ext f
    rw [mem_periodicSchrodinger_domain_iff, LinearMap.mem_domain_domainOperator_iff]
    simp only [ContinuousLinearMap.coe_coe]
  apply LinearPMap.ext (f := periodicSchrodinger T V)
    (g := (inclusion (E := ℂ) zero_le_two).toLinearMap.domainOperator
      (periodicH2Operator V).toLinearMap (inclusion_injective zero_le_two)) hdom
  intro f hf hg
  obtain ⟨a, rfl⟩ := (mem_periodicSchrodinger_domain_iff V f).mp hf
  rw [periodicSchrodinger_apply_inclusion]
  simpa only [ContinuousLinearMap.coe_coe, periodicH2Operator_apply] using
    (LinearMap.domainOperator_apply_mk
      (inclusion (E := ℂ) zero_le_two).toLinearMap
      (periodicH2Operator V).toLinearMap (inclusion_injective zero_le_two) a hg).symm

theorem periodicSchrodinger_mem_spectrum_iff_ker (V : C(AddCircle T, ℝ)) (z : ℂ) :
    z ∈ (periodicSchrodinger T V).spectrum ↔
      ((periodicSchrodinger T V).subScalar z).ker ≠ ⊥ := by
  rw [periodicSchrodinger_eq_domainOperator]
  apply ContinuousLinearMap.mem_spectrum_domainOperator_iff
    (isCompactOperator_inclusion (E := ℂ) (by norm_num : (0 : ℝ) < 2))
  rw [← periodicSchrodinger_eq_domainOperator]
  exact ⟨Complex.I, (periodicSchrodinger_isSelfAdjoint V).I_mem_resolventSet⟩

/-- The real spectrum of the actual periodic continuum operator. -/
def periodicSchrodingerSpectrum (T : ℝ) [Fact (0 < T)] (V : C(AddCircle T, ℝ)) : Set ℝ :=
  LinearPMap.realSpectrum (periodicSchrodinger T V)

/-- Every actual spectral point, and only such a point, has an actual nonzero
periodic H² eigenfunction with the full differential operator action. -/
theorem periodicSchrodingerSpectrum_iff_eigenfunction (V : C(AddCircle T, ℝ))
    (energy : ℝ) :
    energy ∈ periodicSchrodingerSpectrum T V ↔
      ∃ a : CircleSobolev 2 ℂ, a ≠ 0 ∧
        periodicH2SchrodingerAction V a = (energy : ℂ) • inclusion zero_le_two a := by
  change energy ∈ LinearPMap.realSpectrum (periodicSchrodinger T V) ↔ _
  rw [LinearPMap.mem_realSpectrum_iff, periodicSchrodinger_mem_spectrum_iff_ker,
    Submodule.ne_bot_iff]
  constructor
  · rintro ⟨f, hf, hf0⟩
    obtain ⟨hfd, hfe⟩ := LinearPMap.mem_ker_subScalar_iff.mp hf
    obtain ⟨a, rfl⟩ := (mem_periodicSchrodinger_domain_iff V f).mp hfd
    refine ⟨a, ?_, ?_⟩
    · intro ha
      apply hf0
      rw [ha, map_zero]
    · rw [periodicSchrodinger_apply_inclusion] at hfe
      exact hfe
  · rintro ⟨a, ha0, hae⟩
    refine ⟨inclusion zero_le_two a, ?_, ?_⟩
    · apply LinearPMap.mem_ker_subScalar_iff.mpr
      refine ⟨(mem_periodicSchrodinger_domain_iff V _).mpr ⟨a, rfl⟩, ?_⟩
      rw [periodicSchrodinger_apply_inclusion]
      exact hae
    · intro h
      exact ha0 ((inclusion_injective zero_le_two) (by simpa only [map_zero] using h))

end Cantor.Operators

#print axioms Cantor.Operators.periodicSchrodinger_eq_domainOperator
#print axioms Cantor.Operators.periodicSchrodingerSpectrum_iff_eigenfunction
