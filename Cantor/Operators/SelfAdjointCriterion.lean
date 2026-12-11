/-
Copyright (c) 2026 Spectra Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Adam Bornemann
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! Attributed port of the genuine von Neumann criterion from Spectra commit
8dbaaf6728d1342ae16acf79fd7eef7c59b37e63, OneParameterUnitaryGroup/Basic.lean.
The proof uses actual partial-operator adjoints; no custom axioms or spectral
existence assumptions are introduced. Port target: Lean 4.35.0. -/

public section

open Complex
open scoped InnerProductSpace Topology

namespace Cantor.Operators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isSelfAdjoint_of_surjective_addSub
    (A : H →ₗ.[ℂ] H) (hsym : A.IsFormalAdjoint A)
    (hdense : Dense (A.domain : Set H))
    (hplus : ∀ φ : H, ∃ ψ : A.domain, A ψ + I • (ψ : H) = φ)
    (hminus : ∀ φ : H, ∃ ψ : A.domain, A ψ - I • (ψ : H) = φ) :
    IsSelfAdjoint A := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hsym.le_adjoint hdense)        -- ← feed density here
  -- ⊢ A† ≤ A.  First: ker(A† − iI) = 0, using surjectivity of A + iI.
  have hker : ∀ w : (A.adjoint).domain, A.adjoint w = I • (w : H) → (w : H) = 0 := by
    intro w hw
    obtain ⟨v, hv⟩ := hplus (w : H)                -- hv : A v + I•(v:H) = (w:H)
    have hadj : ⟪A.adjoint w, (v : H)⟫_ℂ = ⟪(w : H), A v⟫_ℂ :=
      LinearPMap.adjoint_isFormalAdjoint hdense w v      -- ← was (T := A) w v
    rw [hw, inner_smul_left, Complex.conj_I] at hadj   -- hadj : -I * ⟪w,v⟫ = ⟪w, A v⟫
    have key : ⟪(w : H), A v⟫_ℂ + I * ⟪(w : H), (v : H)⟫_ℂ = ⟪(w : H), (w : H)⟫_ℂ := by
      rw [← inner_smul_right, ← inner_add_right, hv]
    have hww : ⟪(w : H), (w : H)⟫_ℂ = 0 := by rw [← key, ← hadj]; ring
    exact inner_self_eq_zero.mp hww
  -- Now A† ≤ A via eqLocus.
  apply LinearPMap.le_of_eqLocus_ge
  intro w hw                                        -- hw : w ∈ (A.adjoint).domain
  set W : (A.adjoint).domain := ⟨w, hw⟩ with hWdef
  obtain ⟨x, hx⟩ := hminus (A.adjoint W - I • (W : H))   -- hx : A x - I•(x:H) = A† W - I•(W:H)
  have hxin : (x : H) ∈ (A.adjoint).domain := (hsym.le_adjoint hdense).1 x.2
  have hxeq : A.adjoint (⟨(x : H), hxin⟩ : (A.adjoint).domain) = A x :=
    ((hsym.le_adjoint hdense).2 (x := x) (y := ⟨(x : H), hxin⟩) rfl).symm
  set W' : (A.adjoint).domain := W - ⟨(x : H), hxin⟩ with hW'def
  have hW'val : (W' : H) = (W : H) - (x : H) := rfl
  have hrearr : A.adjoint W - A x = I • (W : H) - I • (x : H) := by
    have h2 : A.adjoint W = A x - I • (x : H) + I • (W : H) := by rw [hx]; abel
    rw [h2]; abel
  have hAW' : A.adjoint W' = I • (W' : H) := by
    have e1 : A.adjoint W' = A.adjoint W - A x := by
      rw [hW'def, LinearPMap.map_sub, hxeq]
    rw [e1, hrearr, hW'val, smul_sub]
  have hWx : (W : H) = (x : H) := sub_eq_zero.mp (hW'val ▸ hker W' hAW')
  have hwx : w = (x : H) := by
    have hWcoe : (W : H) = w := by rw [hWdef]
    rw [← hWcoe]; exact hWx
  subst hwx
  exact ⟨hw, x.2, hxeq⟩


/-! Bounded-perturbation proof adapted from TauCeti commit
2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0,
Analysis/InnerProductSpace/LinearPMap/Constructions.lean.
Copyright 2026 Kitware, Inc.; authors Jon Crall and Claude Opus 5.
Apache-2.0; itself adapted from Spectra
8dbaaf6728d1342ae16acf79fd7eef7c59b37e63. Modified to take the proved symmetry
identity directly and specialize to complex Hilbert spaces. -/

/-- Bounded symmetric perturbations preserve actual partial-operator
self-adjointness and leave the domain unchanged. -/
theorem isSelfAdjoint_bounded_perturbation {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {T : H →L[ℂ] H} (hTsym : ∀ u v : H, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) :
    IsSelfAdjoint (T.toLinearMap +ᵥ A) := by
  set B := T.toLinearMap +ᵥ A
  have hB_apply (x : A.domain) : B x = T (x : H) + A x := by
    change (T.toLinearMap +ᵥ A) x = T (x : H) + A x
    exact LinearPMap.vadd_apply T.toLinearMap A x
  have hdense : Dense (A.domain : Set H) := hA.dense_domain
  have hsymA : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hdense
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  have hsymB : B.IsFormalAdjoint B := by
    intro x y
    rw [hB_apply x, hB_apply y, inner_add_left, inner_add_right,
      hsymA x y, hTsym (x : H) (y : H)]
  have hsub : ∀ y : H, y ∈ (LinearPMap.adjoint B).domain → y ∈ A.domain := by
    intro y hy
    rw [LinearPMap.mem_adjoint_domain_iff] at hy
    have hTcont : Continuous fun x : A.domain => ⟪y, T (x : H)⟫_ℂ :=
      ((innerSL ℂ y).comp (T.comp (Submodule.subtypeL A.domain))).continuous
    have hAcont : Continuous ((innerₛₗ ℂ y).comp A.toFun) := by
      have hsplit : (fun x : A.domain => ((innerₛₗ ℂ y).comp A.toFun) x) =
          fun x : A.domain => ((innerₛₗ ℂ y).comp B.toFun) x - ⟪y, T (x : H)⟫_ℂ := by
        funext x
        simp only [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply]
        rw [hB_apply x, inner_add_right]
        abel
      have hcont : Continuous fun x : A.domain => ((innerₛₗ ℂ y).comp A.toFun) x := by
        rw [hsplit]
        exact hy.sub hTcont
      exact hcont
    have hmemA : y ∈ (LinearPMap.adjoint A).domain :=
      (LinearPMap.mem_adjoint_domain_iff (T := A) y).mpr hAcont
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hmemA
  have hle : B ≤ LinearPMap.adjoint B :=
    LinearPMap.IsFormalAdjoint.le_adjoint (T := B) (S := B) hdense hsymB
  have hdomeq : B.domain = (LinearPMap.adjoint B).domain :=
    le_antisymm hle.1 (fun y hy => hsub y hy)
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle hdomeq).symm

/-- A densely defined symmetric operator with an onto real shift is
self-adjoint. This variant is useful for a nonnegative operator's positive
real resolvent, and is proved directly from the actual adjoint domain. -/
theorem isSelfAdjoint_of_surjective_realShift
    (A : H →ₗ.[ℂ] H) (hsym : A.IsFormalAdjoint A)
    (hdense : Dense (A.domain : Set H)) (r : ℝ)
    (hsurj : ∀ φ : H, ∃ ψ : A.domain, A ψ + (r : ℂ) • (ψ : H) = φ) :
    IsSelfAdjoint A := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hsym.le_adjoint hdense)
  have hker : ∀ w : A.adjoint.domain,
      A.adjoint w = -(r : ℂ) • (w : H) → (w : H) = 0 := by
    intro w hw
    obtain ⟨v, hv⟩ := hsurj (w : H)
    have hadj := A.adjoint_isFormalAdjoint hdense w v
    rw [hw, inner_smul_left, map_neg, Complex.conj_ofReal] at hadj
    have key : ⟪(w : H), A v⟫_ℂ + (r : ℂ) * ⟪(w : H), (v : H)⟫_ℂ =
        ⟪(w : H), (w : H)⟫_ℂ := by
      rw [← inner_smul_right, ← inner_add_right, hv]
    have hww : ⟪(w : H), (w : H)⟫_ℂ = 0 := by
      rw [← key, ← hadj]
      ring
    exact inner_self_eq_zero.mp hww
  apply LinearPMap.le_of_eqLocus_ge
  intro w hw
  let W : A.adjoint.domain := ⟨w, hw⟩
  obtain ⟨x, hx⟩ := hsurj (A.adjoint W + (r : ℂ) • (W : H))
  have hxin : (x : H) ∈ A.adjoint.domain := (hsym.le_adjoint hdense).1 x.2
  have hxeq : A.adjoint (⟨(x : H), hxin⟩ : A.adjoint.domain) = A x :=
    ((hsym.le_adjoint hdense).2 (x := x) (y := ⟨(x : H), hxin⟩) rfl).symm
  let W' : A.adjoint.domain := W - ⟨(x : H), hxin⟩
  have hW'val : (W' : H) = (W : H) - (x : H) := rfl
  have hrearr : A.adjoint W - A x =
      -(r : ℂ) • (W : H) + (r : ℂ) • (x : H) := by
    have heq : A.adjoint W = A x + (r : ℂ) • (x : H) - (r : ℂ) • (W : H) :=
      eq_sub_iff_add_eq.mpr hx.symm
    rw [heq, neg_smul]
    abel
  have hAW' : A.adjoint W' = -(r : ℂ) • (W' : H) := by
    have e1 : A.adjoint W' = A.adjoint W - A x := by
      dsimp [W']
      rw [LinearPMap.map_sub, hxeq]
    rw [e1, hrearr, hW'val]
    simp only [neg_smul, smul_sub]
    abel
  have hWx : (W : H) = (x : H) := sub_eq_zero.mp (hW'val ▸ hker W' hAW')
  have hwx : w = (x : H) := hWx
  subst hwx
  exact ⟨hw, x.2, hxeq⟩

end Cantor.Operators

#print axioms Cantor.Operators.isSelfAdjoint_of_surjective_addSub
#print axioms Cantor.Operators.isSelfAdjoint_bounded_perturbation
#print axioms Cantor.Operators.isSelfAdjoint_of_surjective_realShift
