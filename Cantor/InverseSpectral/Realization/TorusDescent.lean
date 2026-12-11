module

public import Cantor.InverseSpectral.Realization.TorusFlow
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousMap.Basic

/-! # Continuous descent through the actual finite torus projection -/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Function Topology

def torusProjection {N : ℕ} (x : Fin N → ℝ) : FiniteTorus N := fun j => (x j : AddCircle (1 : ℝ))

theorem isOpenQuotientMap_torusProjection (N : ℕ) :
    IsOpenQuotientMap (torusProjection (N := N)) := by
  change IsOpenQuotientMap (Pi.map (fun _ : Fin N => ((↑) : ℝ → AddCircle (1 : ℝ))))
  exact IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

theorem torusProjection_eq_iff_int {N : ℕ} (x y : Fin N → ℝ) :
    torusProjection x=torusProjection y ↔ ∃ n : Fin N → ℤ, x=y+(fun j => (n j : ℝ)) := by
  constructor
  · intro h
    have hcoord (j : Fin N) : ∃ n : ℤ, x j=y j+(n : ℝ) := by
      have hxy : (x j : AddCircle (1 : ℝ))=(y j : AddCircle (1 : ℝ)) := congrFun h j
      have hmem : x j-y j∈AddSubgroup.zmultiples (1 : ℝ) :=
        QuotientAddGroup.eq_iff_sub_mem.mp hxy
      obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      refine ⟨n,?_⟩
      simp only [zsmul_eq_mul, mul_one] at hn
      linarith
    choose n hn using hcoord
    exact ⟨n,funext hn⟩
  · rintro ⟨n,rfl⟩
    ext j
    simp [torusProjection, AddCircle.coe_add]

def torusProjectionMap (N : ℕ) : C((Fin N → ℝ), FiniteTorus N) :=
  ⟨torusProjection,(isOpenQuotientMap_torusProjection N).continuous⟩

def descendIntegerPeriodic {N : ℕ} (f : C((Fin N → ℝ), ℝ))
    (hp : ∀ x : Fin N → ℝ, ∀ n : Fin N → ℤ, f (x+(fun j => (n j : ℝ)))=f x) :
    C(FiniteTorus N, ℝ) :=
  (show IsQuotientMap (torusProjectionMap N) from
    (isOpenQuotientMap_torusProjection N).isQuotientMap).lift f (by
      intro x y h
      obtain ⟨n,hn⟩ := (torusProjection_eq_iff_int x y).mp h
      rw [hn]
      exact hp y n)

@[simp] theorem descendIntegerPeriodic_projection {N : ℕ} (f : C((Fin N → ℝ), ℝ))
    (hp : ∀ x : Fin N → ℝ, ∀ n : Fin N → ℤ, f (x+(fun j => (n j : ℝ)))=f x)
    (x : Fin N → ℝ) : descendIntegerPeriodic f hp (torusProjection x)=f x := by
  have h := (show IsQuotientMap (torusProjectionMap N) from
    (isOpenQuotientMap_torusProjection N).isQuotientMap).lift_comp f (by
      intro x y h
      obtain ⟨n,hn⟩ := (torusProjection_eq_iff_int x y).mp h
      rw [hn]
      exact hp y n)
  exact congrArg (fun g : C((Fin N → ℝ), ℝ) => g x) h

#print axioms isOpenQuotientMap_torusProjection
#print axioms torusProjection_eq_iff_int
#print axioms descendIntegerPeriodic_projection

end Cantor.InverseSpectral.Realization
