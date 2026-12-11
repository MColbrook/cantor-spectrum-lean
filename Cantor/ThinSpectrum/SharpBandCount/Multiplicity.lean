module

public import Cantor.ThinSpectrum.BandCount.EigenCount
public import Cantor.Operators.IdentityEdgePerturbation
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Counting full actual eigenspace dimensions

Orthonormal bases of the genuine eigenkernels form one independent family
inside any finite-dimensional subspace containing those kernels. This counts
multiplicity rather than only distinct spectral values. Canonical Mathlib
orthonormal-basis and eigenvector-independence proofs are reused.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.ThinSpectrum.SharpBandCount

open Cantor.Operators BandCount
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem sum_eigenKernel_finrank_le {ι : Type*} [Fintype ι]
    (A : H→ₗ.[ℂ]H) (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (energy : ι→ℝ) (hinj : Function.Injective energy) (U : Submodule ℂ H)
    [FiniteDimensional ℂ U] (hKU : ∀ i,eigenKernel A (energy i:ℂ)≤U) :
    (∑ i,Module.finrank ℂ (eigenKernel A (energy i:ℂ)))≤Module.finrank ℂ U := by
  classical
  let K (i : ι) := eigenKernel A (energy i:ℂ)
  letI (i : ι) : FiniteDimensional ℂ (K i) := eigenKernel_finiteDimensional A hcompact (energy i:ℂ)
  let b (i : ι) := stdOrthonormalBasis ℂ (K i)
  let J := Σ i : ι,Fin (Module.finrank ℂ (K i))
  let v : J→U := fun j=>⟨(b j.1 j.2:H),hKU j.1 (b j.1 j.2).property⟩
  have hli : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro j hz
      apply (b j.1).orthonormal.ne_zero j.2
      apply Subtype.ext
      exact congrArg (fun x : U=>(x:H)) hz
    · rintro ⟨i,j⟩ ⟨k,l⟩ hneq
      by_cases hik : i=k
      · subst k
        have hjl : j≠l := by intro h;apply hneq;cases h;rfl
        change ⟪b i j,b i l⟫_ℂ=0
        exact (b i).orthonormal.2 hjl
      · change ⟪(b i j:H),(b k l:H)⟫_ℂ=0
        obtain ⟨hdi,hai⟩ := LinearPMap.mem_ker_subScalar_iff.mp (b i j).property
        obtain ⟨hdk,hak⟩ := LinearPMap.mem_ker_subScalar_iff.mp (b k l).property
        exact inner_eq_zero_of_distinct_eigenvalues A hA ⟨(b i j:H),hdi⟩ ⟨(b k l:H),hdk⟩
          hai hak (fun he=>hik (hinj he))
  simpa only [J,Fintype.card_sigma,Fintype.card_fin] using hli.fintype_card_le_finrank

theorem finrank_ge_two_of_nonscalar [FiniteDimensional ℂ H]
    (B : H→L[ℂ]H) (hB : ∀ x y,inner ℂ (B x) y=inner ℂ x (B y))
    (hnonscalar : ¬∃ k : ℝ,∀ x,B x=(k:ℂ) • x) : 2≤Module.finrank ℂ H := by
  obtain ⟨k1,k2,hk,x1,x2,hx1,hx2,he1,he2⟩ := exists_distinct_eigenvectors_of_not_scalar B hB hnonscalar
  let mu : Fin 2→ℂ := ![(k1:ℂ),(k2:ℂ)]
  let v : Fin 2→H := ![x1,x2]
  have hmu : Function.Injective mu := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h : k1=k2 := Complex.ofReal_injective hij
      exact False.elim (hk.ne h)
    · have h : k2=k1 := Complex.ofReal_injective hij
      exact False.elim (hk.ne h.symm)
    · rfl
  have heig : ∀ i,Module.End.HasEigenvector B.toLinearMap (mu i) (v i) := by
    intro i
    fin_cases i
    · exact ⟨(Module.End.mem_eigenspace_iff).mpr he1,hx1⟩
    · exact ⟨(Module.End.mem_eigenspace_iff).mpr he2,hx2⟩
  have hli := Module.End.eigenvectors_linearIndependent' B.toLinearMap mu hmu v heig
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

#print axioms sum_eigenKernel_finrank_le
#print axioms finrank_ge_two_of_nonscalar

end Cantor.ThinSpectrum.SharpBandCount
