module

public import Cantor.Operators.Periodic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Analysis.Sobolev.Circle.Antiperiodic.Basic

/-!
# Genuine Fourier-supported restrictions of the circle Laplacian

Frequency support is a closed Hilbert subspace of the actual periodic L²
space. The Fourier indicator is its orthogonal projection and preserves H².
Consequently the genuine Laplacian restricts to a self-adjoint operator with
compact resolvent. Odd support is the antiperiodic boundary condition on the
double cover, by the canonical continuous-representative theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance 2000] NormedSpace.toModule

local instance complexScalar_normedSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

theorem circle_starProjection_supported (S : Set ℤ) (a : CircleSobolev 0 ℂ) :
    (supported 0 ℂ S).starProjection a = indicator S a := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (indicator_mem_supported S a)
  rw [orthogonal_supported]
  have hsub : a - indicator S a = indicator Sᶜ a := by
    apply sub_eq_iff_eq_add.mpr
    exact (indicator_add_indicator_compl S a).symm.trans (add_comm _ _)
  rw [hsub]
  exact indicator_mem_supported Sᶜ a

theorem circleLaplacian_invariant_supported (T : ℝ) (S : Set ℤ) :
    (laplacianRealization ℂ T).IsInvariant (supported 0 ℂ S) := by
  apply LinearPMap.isInvariant_iff.mpr
  intro a ha
  apply mem_supported'.mpr
  intro n hn
  rw [coeff_laplacianRealization_apply, mem_supported'.mp ha n hn, smul_zero]

theorem circleLaplacian_reducing_supported (T : ℝ) (S : Set ℤ) :
    (laplacianRealization ℂ T).IsReducing (supported 0 ℂ S) where
  starProjection_mem_domain := by
    intro f hf
    rw [circle_starProjection_supported]
    obtain ⟨a, rfl⟩ := mem_domain_laplacianRealization_iff.mp hf
    rw [← inclusion_indicator]
    exact inclusion_mem_domain_laplacianRealization (indicator S a)
  isInvariant := circleLaplacian_invariant_supported T S
  isInvariant_orthogonal := by
    rw [orthogonal_supported]
    exact circleLaplacian_invariant_supported T Sᶜ

/-- The actual circle Laplacian restricted to a closed Fourier support space. -/
def supportedCircleLaplacian (T : ℝ) (S : Set ℤ) :
    supported 0 ℂ S →ₗ.[ℂ] supported 0 ℂ S :=
  (laplacianRealization ℂ T).restrict (circleLaplacian_invariant_supported T S).apply_mem

theorem supportedCircleLaplacian_isSelfAdjoint (T : ℝ) (hT : T ≠ 0) (S : Set ℤ) :
    IsSelfAdjoint (supportedCircleLaplacian T S) :=
  (circleLaplacian_reducing_supported T S).isSelfAdjoint_restrict
    (isSelfAdjoint_laplacianRealization hT)

theorem supportedCircleLaplacian_hasCompactResolvent (T : ℝ) (hT : T ≠ 0) (S : Set ℤ) :
    (supportedCircleLaplacian T S).HasCompactResolvent :=
  (circleLaplacian_reducing_supported T S).hasCompactResolvent_restrict
    (hasCompactResolvent_laplacianRealization hT)

/-- Actual antiperiodic L² on the circle's double-cover realization. -/
abbrev AntiperiodicL2 := antiperiodic 0 ℂ

/-- The genuine antiperiodic negative second derivative on a double cover of
period T. Its functions have antiperiod T/2. -/
def antiperiodicLaplacian (T : ℝ) : AntiperiodicL2 →ₗ.[ℂ] AntiperiodicL2 :=
  supportedCircleLaplacian T {n | Odd n}

theorem antiperiodicLaplacian_isSelfAdjoint (T : ℝ) (hT : T ≠ 0) :
    IsSelfAdjoint (antiperiodicLaplacian T) :=
  supportedCircleLaplacian_isSelfAdjoint T hT _

theorem antiperiodicLaplacian_hasCompactResolvent (T : ℝ) (hT : T ≠ 0) :
    (antiperiodicLaplacian T).HasCompactResolvent :=
  supportedCircleLaplacian_hasCompactResolvent T hT _

end Cantor.Operators

#print axioms Cantor.Operators.circleLaplacian_reducing_supported
#print axioms Cantor.Operators.antiperiodicLaplacian_isSelfAdjoint
#print axioms Cantor.Operators.antiperiodicLaplacian_hasCompactResolvent
