/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of reused resolvent definitions: The Tau Ceti contributors
Adapted for this project by the operator_foundations AI agent, 9 December 2026.
-/
module

public import Cantor.Operators.FreeSelfAdjoint

/-!
# Genuine spectrum of partially defined continuum operators

The spectrum below is failure of a bounded continuous two-sided inverse for
z−A on the actual operator domain. It is the standard unbounded-operator
definition, with the inverse mapping the entire Hilbert space into the domain.
It is not an arbitrary set assigned to a potential.

The definition and inverse-uniqueness argument are adapted from canonical
TauCeti commit 2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0,
Topology/Algebra/Module/LinearPMap/Resolvent/Basic.lean, copyright 2026 the
Tau Ceti contributors, Apache-2.0. They are placed in this project's namespace
to avoid conflicts if the full canonical TauCeti dependency is later adopted.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open scoped Topology BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A genuine bounded inverse to z−A on the actual partial operator domain. -/
structure IsResolventAt (A : H →ₗ.[ℂ] H) (z : ℂ) (R : H →L[ℂ] H) : Prop where
  mem_domain (y : H) : R y ∈ A.domain
  smul_sub_apply (y : H) : z • R y - A ⟨R y, mem_domain y⟩ = y
  apply_smul_sub (x : A.domain) : R (z • (x : H) - A x) = (x : H)

theorem IsResolventAt.unique {A : H →ₗ.[ℂ] H} {z : ℂ} {R R' : H →L[ℂ] H}
    (h : IsResolventAt A z R) (h' : IsResolventAt A z R') : R = R' := by
  ext y
  have hy := h.apply_smul_sub ⟨R' y, h'.mem_domain y⟩
  rwa [h'.smul_sub_apply y] at hy

theorem IsResolventAt.smul_sub_bijective {A : H →ₗ.[ℂ] H} {z : ℂ}
    {R : H →L[ℂ] H} (h : IsResolventAt A z R) :
    Function.Bijective (fun x : A.domain => z • (x : H) - A x) := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    apply Subtype.ext
    rw [← h.apply_smul_sub x, ← h.apply_smul_sub y, hxy]
  · exact fun y => ⟨⟨R y, h.mem_domain y⟩, h.smul_sub_apply y⟩

/-- The standard resolvent set of the actual partially defined operator. -/
def resolventSet (A : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ∃ R : H →L[ℂ] H, IsResolventAt A z R}

/-- The complex spectrum of the actual partially defined operator. -/
def complexSpectrum (A : H →ₗ.[ℂ] H) : Set ℂ := (resolventSet A)ᶜ

/-- The real points of the genuine spectrum, used for a self-adjoint operator. -/
def realSpectrum (A : H →ₗ.[ℂ] H) : Set ℝ :=
  Complex.ofReal ⁻¹' complexSpectrum A

@[simp] theorem mem_resolventSet_iff (A : H →ₗ.[ℂ] H) (z : ℂ) :
    z ∈ resolventSet A ↔ ∃ R : H →L[ℂ] H, IsResolventAt A z R := Iff.rfl

@[simp] theorem mem_realSpectrum_iff (A : H →ₗ.[ℂ] H) (x : ℝ) :
    x ∈ realSpectrum A ↔ ¬∃ R : H →L[ℂ] H, IsResolventAt A (x : ℂ) R := Iff.rfl

theorem exists_resolvent (A : H →ₗ.[ℂ] H) (z : ℂ) :
    ∃ R : H →L[ℂ] H, z ∈ resolventSet A → IsResolventAt A z R := by
  by_cases hz : z ∈ resolventSet A
  · exact ⟨hz.choose, fun _ => hz.choose_spec⟩
  · exact ⟨0, fun h => False.elim (hz h)⟩

/-- The genuine resolvent, with unspecified value away from the resolvent set. -/
def resolvent (A : H →ₗ.[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  (exists_resolvent A z).choose

theorem resolvent_spec {A : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet A) :
    IsResolventAt A z (resolvent A z) := (exists_resolvent A z).choose_spec hz

theorem resolvent_eq_of_isResolventAt {A : H →ₗ.[ℂ] H} {z : ℂ}
    {R : H →L[ℂ] H} (h : IsResolventAt A z R) : resolvent A z = R :=
  (resolvent_spec (show z ∈ resolventSet A from ⟨R, h⟩)).unique h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual real spectrum of the continuum Schrödinger operator on H²(E). -/
def schrodingerSpectrum (V : E →ᵇ ℝ) : Set ℝ := realSpectrum (schrodinger V)

end Cantor.Operators

#print axioms Cantor.Operators.IsResolventAt.unique
#print axioms Cantor.Operators.IsResolventAt.smul_sub_bijective
#print axioms Cantor.Operators.resolvent_eq_of_isResolventAt
