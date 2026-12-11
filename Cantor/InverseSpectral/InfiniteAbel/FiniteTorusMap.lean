module

public import Cantor.InverseSpectral.Realization.FiniteTracePotential

/-! # The genuine full finite Abel torus homeomorphism

The already constructed real Abel homeomorphism is normalized by its
actual period matrix and descends through the ordinary integer lattice.
Both inverse identities are proved on the surjective torus projection.
This constructs the full finite map, rather than only a descended trace
observable. It asserts no infinite inverse or uniform inverse modulus.

Attribution: quotient descent uses Mathlib `IsQuotientMap.lift` and the
checked actual lattice identities in `AbelEquivariance`/`TorusDescent`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Cantor.InverseSpectral.Realization
open Function Topology
open scoped Topology

def descendIntegerMap {N : ℕ} {B : Type*} [TopologicalSpace B]
    (f : C((Fin N→ℝ),B))
    (hp : ∀x : Fin N→ℝ,∀n : Fin N→ℤ,f (x+(fun j=>(n j:ℝ)))=f x) :
    C(FiniteTorus N,B) :=
  (show IsQuotientMap (torusProjectionMap N) from
    (isOpenQuotientMap_torusProjection N).isQuotientMap).lift f (by
      intro x y h
      obtain ⟨n,hn⟩ := (torusProjection_eq_iff_int x y).mp h
      rw [hn]
      exact hp y n)

theorem descendIntegerMap_projection {N : ℕ} {B : Type*} [TopologicalSpace B]
    (f : C((Fin N→ℝ),B))
    (hp : ∀x : Fin N→ℝ,∀n : Fin N→ℤ,f (x+(fun j=>(n j:ℝ)))=f x)
    (x : Fin N→ℝ) : descendIntegerMap f hp (torusProjection x)=f x := by
  have h := (show IsQuotientMap (torusProjectionMap N) from
    (isOpenQuotientMap_torusProjection N).isQuotientMap).lift_comp f (by
      intro x y h
      obtain ⟨n,hn⟩ := (torusProjection_eq_iff_int x y).mp h
      rw [hn]
      exact hp y n)
  exact congrArg (fun g : C((Fin N→ℝ),B)=>g x) h

theorem torusProjection_add_integer {N : ℕ} (x : Fin N→ℝ) (n : Fin N→ℤ) :
    torusProjection (x+(fun j=>(n j:ℝ)))=torusProjection x := by
  ext j
  simp [torusProjection,AddCircle.coe_add]

theorem integer_equivariant_symm {N : ℕ} (h : (Fin N→ℝ)≃ₜ(Fin N→ℝ))
    (hp : ∀x : Fin N→ℝ,∀n : Fin N→ℤ,h (x+(fun j=>(n j:ℝ)))=h x+(fun j=>(n j:ℝ))) :
    ∀x : Fin N→ℝ,∀n : Fin N→ℤ,h.symm (x+(fun j=>(n j:ℝ)))=h.symm x+(fun j=>(n j:ℝ)) := by
  intro x n
  apply h.injective
  rw [h.apply_symm_apply,hp,h.apply_symm_apply]

def integerQuotientHomeomorph {N : ℕ} (h : (Fin N→ℝ)≃ₜ(Fin N→ℝ))
    (hp : ∀x : Fin N→ℝ,∀n : Fin N→ℤ,h (x+(fun j=>(n j:ℝ)))=h x+(fun j=>(n j:ℝ))) :
    FiniteTorus N≃ₜFiniteTorus N := by
  let f : C((Fin N→ℝ),FiniteTorus N) :=
    ⟨fun x=>torusProjection (h x),(isOpenQuotientMap_torusProjection N).continuous.comp h.continuous⟩
  let g : C((Fin N→ℝ),FiniteTorus N) :=
    ⟨fun x=>torusProjection (h.symm x),(isOpenQuotientMap_torusProjection N).continuous.comp h.symm.continuous⟩
  have hfp : ∀x : Fin N→ℝ,∀n : Fin N→ℤ,f (x+(fun j=>(n j:ℝ)))=f x := by
    intro x n
    change torusProjection (h (x+(fun j=>(n j:ℝ))))=torusProjection (h x)
    rw [hp,torusProjection_add_integer]
  have hgp : ∀x : Fin N→ℝ,∀n : Fin N→ℤ,g (x+(fun j=>(n j:ℝ)))=g x := by
    intro x n
    change torusProjection (h.symm (x+(fun j=>(n j:ℝ))))=torusProjection (h.symm x)
    rw [integer_equivariant_symm h hp,torusProjection_add_integer]
  refine ⟨⟨descendIntegerMap f hfp,descendIntegerMap g hgp,?_,?_⟩,
    (descendIntegerMap f hfp).continuous,(descendIntegerMap g hgp).continuous⟩
  · intro t
    obtain ⟨x,rfl⟩ := (isOpenQuotientMap_torusProjection N).surjective t
    rw [descendIntegerMap_projection]
    change descendIntegerMap g hgp (torusProjection (h x))=torusProjection x
    rw [descendIntegerMap_projection]
    exact congrArg torusProjection (h.symm_apply_apply x)
  · intro t
    obtain ⟨x,rfl⟩ := (isOpenQuotientMap_torusProjection N).surjective t
    rw [descendIntegerMap_projection]
    change descendIntegerMap f hfp (torusProjection (h.symm x))=torusProjection x
    rw [descendIntegerMap_projection]
    exact congrArg torusProjection (h.apply_symm_apply x)

theorem integerQuotientHomeomorph_projection {N : ℕ} (h : (Fin N→ℝ)≃ₜ(Fin N→ℝ))
    (hp : ∀x : Fin N→ℝ,∀n : Fin N→ℤ,h (x+(fun j=>(n j:ℝ)))=h x+(fun j=>(n j:ℝ)))
    (x : Fin N→ℝ) :
    integerQuotientHomeomorph h hp (torusProjection x)=torusProjection (h x) := by
  let f : C((Fin N→ℝ),FiniteTorus N) :=
    ⟨fun y=>torusProjection (h y),(isOpenQuotientMap_torusProjection N).continuous.comp h.continuous⟩
  have hfp : ∀y : Fin N→ℝ,∀n : Fin N→ℤ,f (y+(fun j=>(n j:ℝ)))=f y := by
    intro y n
    change torusProjection (h (y+(fun j=>(n j:ℝ))))=torusProjection (h y)
    rw [hp,torusProjection_add_integer]
  change descendIntegerMap f hfp (torusProjection x)=f x
  exact descendIntegerMap_projection f hfp x

#print axioms descendIntegerMap_projection
#print axioms torusProjection_add_integer
#print axioms integer_equivariant_symm
#print axioms integerQuotientHomeomorph
#print axioms integerQuotientHomeomorph_projection

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

def normalizedRealAbelHomeomorph : (Fin N→ℝ)≃ₜ(Fin N→ℝ) where
  toFun x := D.periodEquiv.symm (D.abelHomeomorph ((2*Real.pi) • x))
  invFun y := (2*Real.pi)⁻¹ • D.abelHomeomorph.symm (D.periodEquiv y)
  left_inv x := by
    simp only [D.periodEquiv.apply_symm_apply,D.abelHomeomorph.symm_apply_apply,smul_smul,
      inv_mul_cancel₀ (by positivity : 2*Real.pi≠0),one_smul]
  right_inv y := by
    simp only [smul_smul,mul_inv_cancel₀ (by positivity : 2*Real.pi≠0),one_smul,
      D.abelHomeomorph.apply_symm_apply,D.periodEquiv.symm_apply_apply]
  continuous_toFun := by
    have hs : Continuous (fun x : Fin N→ℝ=>(2*Real.pi) • x) := by
      convert! (continuous_const : Continuous (fun _ : Fin N→ℝ=>2*Real.pi)).smul
        (continuous_id : Continuous (fun x : Fin N→ℝ=>x)) using 1
    exact D.periodEquiv.symm.continuous.comp (D.abelHomeomorph.continuous.comp hs)
  continuous_invFun := by
    convert! (continuous_const : Continuous (fun _ : Fin N→ℝ=>(2*Real.pi)⁻¹)).smul
      (D.abelHomeomorph.symm.continuous.comp D.periodEquiv.continuous) using 1

theorem normalizedRealAbelHomeomorph_add_integer (x : Fin N→ℝ) (n : Fin N→ℤ) :
    D.normalizedRealAbelHomeomorph (x+(fun j=>(n j:ℝ)))=
      D.normalizedRealAbelHomeomorph x+(fun j=>(n j:ℝ)) := by
  have hangle : (2*Real.pi) • (x+(fun j=>(n j:ℝ)))=
      (2*Real.pi) • x+D.anglePeriod n := by
    ext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,anglePeriod,zsmul_eq_mul]
    ring
  change D.periodEquiv.symm (D.abelMap ((2*Real.pi) • (x+(fun j=>(n j:ℝ)))))=_
  rw [hangle,D.abelMap_add_anglePeriod,map_add]
  have hperiod : D.periodEquiv.symm (D.periodVector n)=(fun j=>(n j:ℝ)) :=
    D.periodEquiv.symm_apply_apply (fun j=>(n j:ℝ))
  rw [hperiod]
  rfl

def finiteAbelTorusHomeomorph : FiniteTorus N≃ₜFiniteTorus N :=
  InfiniteAbel.integerQuotientHomeomorph D.normalizedRealAbelHomeomorph
    D.normalizedRealAbelHomeomorph_add_integer

theorem finiteAbelTorusHomeomorph_projection (x : Fin N→ℝ) :
    D.finiteAbelTorusHomeomorph (torusProjection x)=
      torusProjection (D.periodEquiv.symm (D.abelMap ((2*Real.pi) • x))) := by
  exact InfiniteAbel.integerQuotientHomeomorph_projection _ _ x

#print axioms normalizedRealAbelHomeomorph
#print axioms normalizedRealAbelHomeomorph_add_integer
#print axioms finiteAbelTorusHomeomorph
#print axioms finiteAbelTorusHomeomorph_projection

end Cantor.InverseSpectral.Realization.FiniteGapData
