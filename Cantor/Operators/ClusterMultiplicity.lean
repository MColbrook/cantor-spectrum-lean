module

public import Cantor.Operators.ActualSpectralCluster

/-! Two distinct nearby eigenvalues of a genuine perturbed rank-two
spectral cluster must both be simple. Their full actual eigenspaces inject
jointly into the actual cluster, so multiplicity is counted, not assumed. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem eigenKernels_disjoint (A : H →ₗ.[ℂ] H) (c d : ℂ) (hcd : c ≠ d) :
    Disjoint (eigenKernel A c) (eigenKernel A d) := by
  apply Submodule.disjoint_def.mpr
  intro x hxc hxd
  obtain ⟨hcDom, hcEq⟩ := LinearPMap.mem_ker_subScalar_iff.mp hxc
  obtain ⟨hdDom, hdEq⟩ := LinearPMap.mem_ker_subScalar_iff.mp hxd
  have hzero : (c-d) • x = 0 := by rw [sub_smul, ← hcEq, ← hdEq, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcd)

def eigenKernelPairInSubspace (A : H →ₗ.[ℂ] H) (c d : ℂ) (U : Submodule ℂ H)
    (hc : eigenKernel A c ≤ U) (hd : eigenKernel A d ≤ U) :
    (eigenKernel A c × eigenKernel A d) →ₗ[ℂ] U where
  toFun p := ⟨(p.1 : H) + (p.2 : H), U.add_mem (hc p.1.2) (hd p.2.2)⟩
  map_add' p q := by apply Subtype.ext; change _ + _ + (_ + _) = (_ + _) + (_ + _); abel
  map_smul' k p := by apply Subtype.ext; exact (smul_add k (p.1 : H) (p.2 : H)).symm

theorem eigenKernelPairInSubspace_injective (A : H →ₗ.[ℂ] H) (c d : ℂ)
    (hcd : c ≠ d) (U : Submodule ℂ H)
    (hc : eigenKernel A c ≤ U) (hd : eigenKernel A d ≤ U) :
    Function.Injective (eigenKernelPairInSubspace A c d U hc hd) := by
  intro p q hpq
  have hsum : (p.1 : H) + (p.2 : H) = (q.1 : H) + (q.2 : H) :=
    congrArg (fun u : U => (u : H)) hpq
  have heq : (p.1 : H) - (q.1 : H) = (q.2 : H) - (p.2 : H) := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact hsum.trans (add_comm _ _)
  have hleft := (eigenKernel A c).sub_mem p.1.2 q.1.2
  have hright : (p.1 : H) - (q.1 : H) ∈ eigenKernel A d :=
    heq.symm ▸ (eigenKernel A d).sub_mem q.2.2 p.2.2
  have hz := Submodule.disjoint_def.mp (eigenKernels_disjoint A c d hcd) _ hleft hright
  have hp₁ : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp hz)
  apply Prod.ext hp₁
  apply Subtype.ext
  rw [hp₁] at hsum
  exact add_left_cancel hsum

theorem eigenKernelPair_finrank_le (A : H →ₗ.[ℂ] H)
    (hcompact : A.HasCompactResolvent) (c d : ℂ) (hcd : c ≠ d)
    (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (hc : eigenKernel A c ≤ U) (hd : eigenKernel A d ≤ U) :
    Module.finrank ℂ (eigenKernel A c) + Module.finrank ℂ (eigenKernel A d) ≤
      Module.finrank ℂ U := by
  haveI := eigenKernel_finiteDimensional A hcompact c
  haveI := eigenKernel_finiteDimensional A hcompact d
  simpa only [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective
    (eigenKernelPairInSubspace_injective A c d hcd U hc hd)

theorem finrank_eigenKernel_pos_of_mem_spectrum (A : H →ₗ.[ℂ] H)
    (hcompact : A.HasCompactResolvent) (c : ℂ) (hc : c ∈ A.spectrum) :
    0 < Module.finrank ℂ (eigenKernel A c) := by
  haveI := eigenKernel_finiteDimensional A hcompact c
  obtain ⟨x, hx0, hxe⟩ := (mem_spectrum_iff_eigenvector_of_hasCompactResolvent A hcompact c).mp hc
  let u : eigenKernel A c := ⟨(x : H), LinearPMap.mem_ker_subScalar_iff.mpr ⟨x.2, hxe⟩⟩
  have hu : u ≠ 0 := by intro h; exact hx0 (congrArg (fun v : eigenKernel A c => (v : H)) h)
  haveI : Nontrivial (eigenKernel A c) := ⟨⟨u, 0, hu⟩⟩
  exact Module.finrank_pos

theorem eigenKernel_le_perturbedSpectralCluster (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (hB : ∀ x y, inner ℂ (B x) y = inner ℂ x (B y))
    (eps lam r energy : ℝ) (hnear : |energy-lam| ≤ r) :
    eigenKernel (realPerturbedOperator A B eps) (energy : ℂ) ≤
      perturbedSpectralCluster A hA B hB eps lam r := by
  intro x hx
  obtain ⟨hDom, hEq⟩ := LinearPMap.mem_ker_subScalar_iff.mp hx
  exact eigenvector_mem_perturbedSpectralCluster A hA B hB eps lam r energy ⟨x, hDom⟩ hEq hnear

theorem two_nearby_eigenvalues_simple (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (B : H →L[ℂ] H)
    (hB : ∀ x y, inner ℂ (B x) y = inner ℂ x (B y)) (eps lam r e₁ e₂ : ℝ)
    (hr : 0 ≤ r) (hsmall : eigenComplementInverseNorm A hA (lam : ℂ) * (r + |eps| * ‖B‖) < 1)
    (hrank : Module.finrank ℂ (eigenKernel A (lam : ℂ)) ≤ 2)
    (he₁ : e₁ ∈ (realPerturbedOperator A B eps).realSpectrum)
    (he₂ : e₂ ∈ (realPerturbedOperator A B eps).realSpectrum) (hne : e₁ ≠ e₂)
    (hnear₁ : |e₁-lam| ≤ r) (hnear₂ : |e₂-lam| ≤ r) :
    Module.finrank ℂ (eigenKernel (realPerturbedOperator A B eps) (e₁ : ℂ)) = 1 ∧
      Module.finrank ℂ (eigenKernel (realPerturbedOperator A B eps) (e₂ : ℂ)) = 1 := by
  haveI := perturbedSpectralCluster_finiteDimensional A hA hcompact B hB eps lam r hr hsmall
  have hcompact' := realPerturbedOperator_hasCompactResolvent A hA hcompact B hB eps
  have hbound := (eigenKernelPair_finrank_le _ hcompact' (e₁ : ℂ) (e₂ : ℂ)
    (by exact_mod_cast hne) _
    (eigenKernel_le_perturbedSpectralCluster A hA B hB eps lam r e₁ hnear₁)
    (eigenKernel_le_perturbedSpectralCluster A hA B hB eps lam r e₂ hnear₂)).trans
      ((perturbedSpectralCluster_finrank_le A hA hcompact B hB eps lam r hr hsmall).trans hrank)
  have hpos₁ := finrank_eigenKernel_pos_of_mem_spectrum _ hcompact' (e₁ : ℂ)
    (LinearPMap.mem_realSpectrum_iff.mp he₁)
  have hpos₂ := finrank_eigenKernel_pos_of_mem_spectrum _ hcompact' (e₂ : ℂ)
    (LinearPMap.mem_realSpectrum_iff.mp he₂)
  omega

theorem three_eigenvalues_finrank_le (C : H →ₗ.[ℂ] H) (hC : IsSelfAdjoint C)
    (hcompact : C.HasCompactResolvent) (e₁ e₂ e₃ : ℝ)
    (he₁ : (e₁ : ℂ) ∈ C.spectrum) (he₂ : (e₂ : ℂ) ∈ C.spectrum)
    (he₃ : (e₃ : ℂ) ∈ C.spectrum) (hne₁₂ : e₁ ≠ e₂) (hne₁₃ : e₁ ≠ e₃) (hne₂₃ : e₂ ≠ e₃)
    (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (hK₁ : eigenKernel C (e₁ : ℂ) ≤ U) (hK₂ : eigenKernel C (e₂ : ℂ) ≤ U)
    (hK₃ : eigenKernel C (e₃ : ℂ) ≤ U) : 3 ≤ Module.finrank ℂ U := by
  obtain ⟨x₁, hx₁, hxe₁⟩ :=
    (mem_spectrum_iff_eigenvector_of_hasCompactResolvent C hcompact (e₁ : ℂ)).mp he₁
  obtain ⟨x₂, hx₂, hxe₂⟩ :=
    (mem_spectrum_iff_eigenvector_of_hasCompactResolvent C hcompact (e₂ : ℂ)).mp he₂
  obtain ⟨x₃, hx₃, hxe₃⟩ :=
    (mem_spectrum_iff_eigenvector_of_hasCompactResolvent C hcompact (e₃ : ℂ)).mp he₃
  let u₁ : U := ⟨(x₁ : H), hK₁ (LinearPMap.mem_ker_subScalar_iff.mpr ⟨x₁.2, hxe₁⟩)⟩
  let u₂ : U := ⟨(x₂ : H), hK₂ (LinearPMap.mem_ker_subScalar_iff.mpr ⟨x₂.2, hxe₂⟩)⟩
  let u₃ : U := ⟨(x₃ : H), hK₃ (LinearPMap.mem_ker_subScalar_iff.mpr ⟨x₃.2, hxe₃⟩)⟩
  have hu₁ : u₁ ≠ 0 := by intro h; exact hx₁ (congrArg (fun u : U => (u : H)) h)
  have hu₂ : u₂ ≠ 0 := by intro h; exact hx₂ (congrArg (fun u : U => (u : H)) h)
  have hu₃ : u₃ ≠ 0 := by intro h; exact hx₃ (congrArg (fun u : U => (u : H)) h)
  have hsym : C.IsFormalAdjoint C := by
    have h := C.adjoint_isFormalAdjoint hC.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hC] at h
  have h₁₂ : inner ℂ u₁ u₂ = 0 :=
    hsym.inner_eq_zero_of_apply_eq_smul hxe₁ hxe₂ (by exact_mod_cast hne₁₂)
  have h₁₃ : inner ℂ u₁ u₃ = 0 :=
    hsym.inner_eq_zero_of_apply_eq_smul hxe₁ hxe₃ (by exact_mod_cast hne₁₃)
  have h₂₃ : inner ℂ u₂ u₃ = 0 :=
    hsym.inner_eq_zero_of_apply_eq_smul hxe₂ hxe₃ (by exact_mod_cast hne₂₃)
  let v : Fin 3 → U := ![u₁, u₂, u₃]
  have hv : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> simp [v, hu₁, hu₂, hu₃]
    · intro i j hij
      fin_cases i
      · fin_cases j
        · exact (hij rfl).elim
        · exact h₁₂
        · exact h₁₃
      · fin_cases j
        · exact inner_eq_zero_symm.mpr h₁₂
        · exact (hij rfl).elim
        · exact h₂₃
      · fin_cases j
        · exact inner_eq_zero_symm.mpr h₁₃
        · exact inner_eq_zero_symm.mpr h₂₃
        · exact (hij rfl).elim
  simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank

theorem rankTwoCluster_has_only_two_spectral_values
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (B : H →L[ℂ] H) (hB : ∀ x y, inner ℂ (B x) y = inner ℂ x (B y)) (eps lam r e₁ e₂ : ℝ)
    (hr : 0 ≤ r) (hsmall : eigenComplementInverseNorm A hA (lam : ℂ) * (r + |eps| * ‖B‖) < 1)
    (hrank : Module.finrank ℂ (eigenKernel A (lam : ℂ)) ≤ 2)
    (he₁ : e₁ ∈ (realPerturbedOperator A B eps).realSpectrum)
    (he₂ : e₂ ∈ (realPerturbedOperator A B eps).realSpectrum) (hne : e₁ ≠ e₂)
    (hnear₁ : |e₁-lam| ≤ r) (hnear₂ : |e₂-lam| ≤ r) :
    ∀ e ∈ (realPerturbedOperator A B eps).realSpectrum,
      |e-lam| ≤ r → e = e₁ ∨ e = e₂ := by
  haveI := perturbedSpectralCluster_finiteDimensional A hA hcompact B hB eps lam r hr hsmall
  intro e he hnear
  by_contra hn
  push Not at hn
  have hthree := three_eigenvalues_finrank_le (realPerturbedOperator A B eps)
    (realPerturbedOperator_isSelfAdjoint A hA B hB eps)
    (realPerturbedOperator_hasCompactResolvent A hA hcompact B hB eps) e₁ e₂ e
    (LinearPMap.mem_realSpectrum_iff.mp he₁) (LinearPMap.mem_realSpectrum_iff.mp he₂)
    (LinearPMap.mem_realSpectrum_iff.mp he) hne hn.1.symm hn.2.symm _
    (eigenKernel_le_perturbedSpectralCluster A hA B hB eps lam r e₁ hnear₁)
    (eigenKernel_le_perturbedSpectralCluster A hA B hB eps lam r e₂ hnear₂)
    (eigenKernel_le_perturbedSpectralCluster A hA B hB eps lam r e hnear)
  have htwo := (perturbedSpectralCluster_finrank_le A hA hcompact B hB eps lam r hr hsmall).trans hrank
  omega

end Cantor.Operators

#print axioms Cantor.Operators.two_nearby_eigenvalues_simple
#print axioms Cantor.Operators.rankTwoCluster_has_only_two_spectral_values
