module

public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.FiniteProduct
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Product uniformity and stability of genuine inverse maps

The first lemma uses the actual product uniformity, which tests finitely
many coordinates at a time. The second uses uniform continuity of the
limiting inverse. No inverse modulus is assumed for the approximants.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter Set
open scoped Topology Uniformity

theorem tendstoUniformly_pi_of_coordinate {I X J : Type*} {Y : J → Type*}
    [∀ j, UniformSpace (Y j)] {p : Filter I}
    {F : I → X → ∀ j, Y j} {f : X → ∀ j, Y j}
    (h : ∀ j, TendstoUniformly (fun n x => F n x j) (fun x => f x j) p) :
    TendstoUniformly F f p := by
  rw [tendstoUniformly_iff_tendsto, Pi.uniformity, tendsto_iInf]
  intro j
  rw [tendsto_comap_iff]
  exact tendstoUniformly_iff_tendsto.mp (h j)

theorem tendstoUniformly_inverse_of_uniformContinuous {I X Y : Type*}
    [UniformSpace X] [UniformSpace Y] {p : Filter I}
    (F : I → X ≃ Y) (f : X ≃ Y) (hf : UniformContinuous f.symm)
    (h : TendstoUniformly (fun n x => F n x) f p) :
    TendstoUniformly (fun n y => (F n).symm y) f.symm p := by
  have hg := hf.comp_tendstoUniformly h
  intro u hu
  have hu' : Prod.swap ⁻¹' u ∈ 𝓤 X := by
    exact tendsto_swap_uniformity hu
  filter_upwards [hg _ hu'] with n hn
  intro y
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    mem_preimage, Prod.swap_prod_mk] using hn ((F n).symm y)

theorem tendstoUniformly_homeomorph_inverse {I X Y : Type*}
    [UniformSpace X] [UniformSpace Y] [CompactSpace Y] {p : Filter I}
    (F : I → X ≃ₜ Y) (f : X ≃ₜ Y)
    (h : TendstoUniformly (fun n x => F n x) f p) :
    TendstoUniformly (fun n y => (F n).symm y) f.symm p :=
  tendstoUniformly_inverse_of_uniformContinuous (fun n => (F n).toEquiv)
    f.toEquiv (CompactSpace.uniformContinuous_of_continuous f.symm.continuous) h

theorem tendstoUniformly_finiteProductAbelHomeomorph {M : ℕ → ℕ}
    (K : ∀ n, Cantor.InverseSpectral.Realization.FiniteGapData (M n))
    (perms : ∀ n, Fin (M n) ≃ Fin (M n))
    (hM : Tendsto M atTop atTop) {f : Divisors ℕ → (ℕ → AddCircle (1 : ℝ))}
    (h : ∀ k, TendstoUniformly (fun n theta => extendedFiniteAbelMap K perms n theta k)
      (fun theta => f theta k) atTop) :
    TendstoUniformly (fun n theta => finiteProductAbelHomeomorph (K n) (perms n) theta)
      f atTop := by
  apply tendstoUniformly_pi_of_coordinate
  intro k
  apply (tendstoUniformly_congr ?_).mp (h k)
  filter_upwards [hM.eventually (eventually_gt_atTop k)] with n hn
  funext theta
  exact (finiteProductAbelHomeomorph_eq_extended_retained K perms n k hn theta).symm

#print axioms tendstoUniformly_pi_of_coordinate
#print axioms tendstoUniformly_inverse_of_uniformContinuous
#print axioms tendstoUniformly_homeomorph_inverse
#print axioms tendstoUniformly_finiteProductAbelHomeomorph

end Cantor.InverseSpectral.InfiniteAbel
