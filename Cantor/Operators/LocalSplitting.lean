module

public import Cantor.Operators.ClusterMultiplicity

/-! Full local splitting of a genuine multiplicity-at-most-two compact-
resolvent eigenvalue: the two actual spectral points stay in one controlled
window, are both simple, and exhaust that actual spectral cluster. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem secondOrder_point_in_window (lam eps k C r e : ℝ)
    (heps : 0 < eps) (heps1 : eps < 1) (hC : 0 ≤ C)
    (hbudget : eps * (C + |k| + 2) < r)
    (herr : |e - (lam + eps*k)| < eps^2*(C+1)) : |e-lam| < r := by
  have hsq : eps^2 ≤ eps := by nlinarith
  have hquadr : eps^2*(C+1) ≤ eps*(C+1) :=
    mul_le_mul_of_nonneg_right hsq (by linarith)
  calc
    |e-lam| ≤ |e-(lam+eps*k)| + |eps*k| := by
      convert abs_add_le (e-(lam+eps*k)) (eps*k) using 1 <;> ring
    _ < eps^2*(C+1)+eps*|k| := by
      rw [abs_mul, abs_of_pos heps]
      linarith
    _ ≤ eps*(C+1)+eps*|k| := add_le_add hquadr le_rfl
    _ < eps*(C+|k|+2) := by nlinarith
    _ < r := hbudget

theorem compressed_rankTwo_split_in_window
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (lam : ℝ) (B : H →L[ℂ] H) (hB : ∀ x y, inner ℂ (B x) y = inner ℂ x (B y))
    (x₁ x₂ : eigenKernel A (lam : ℂ)) (hx₁ : (x₁ : H) ≠ 0) (hx₂ : (x₂ : H) ≠ 0)
    (k₁ k₂ : ℝ) (hk : k₁ < k₂)
    (hc₁ : eigenKernelProjection A hA (lam : ℂ) (B x₁) = (k₁ : ℂ) • (x₁ : H))
    (hc₂ : eigenKernelProjection A hA (lam : ℂ) (B x₂) = (k₂ : ℂ) • (x₂ : H))
    (hrank : Module.finrank ℂ (eigenKernel A (lam : ℂ)) ≤ 2)
    (r : ℝ) (hr : 0 < r) (hrsmall : eigenComplementInverseNorm A hA (lam : ℂ) * r < 1/2) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ eps : ℝ, 0 < eps → eps < eps₀ →
      ∃ e₁ e₂ : ℝ, e₁ < e₂ ∧ |e₁-lam| < r ∧ |e₂-lam| < r ∧
        e₁ ∈ (realPerturbedOperator A B eps).realSpectrum ∧
        e₂ ∈ (realPerturbedOperator A B eps).realSpectrum ∧
        Module.finrank ℂ (eigenKernel (realPerturbedOperator A B eps) (e₁ : ℂ)) = 1 ∧
        Module.finrank ℂ (eigenKernel (realPerturbedOperator A B eps) (e₂ : ℂ)) = 1 ∧
        (∀ e ∈ (realPerturbedOperator A B eps).realSpectrum,
          |e-lam| ≤ r → e=e₁ ∨ e=e₂) := by
  let C₁ := correctionBound A hA (lam : ℂ) B (k₁ : ℂ)
  let C₂ := correctionBound A hA (lam : ℂ) B (k₂ : ℂ)
  let L := eigenComplementInverseNorm A hA (lam : ℂ)
  let G := (L+1)*(‖B‖+1)
  have hC₁ : 0 ≤ C₁ := correctionBound_nonneg A hA (lam : ℂ) B (k₁ : ℂ)
  have hC₂ : 0 ≤ C₂ := correctionBound_nonneg A hA (lam : ℂ) B (k₂ : ℂ)
  have hL : 0 ≤ L := norm_nonneg _
  have hG : 0 < G := by dsimp [G]; positivity
  have hD : 0 < C₁+C₂+2 := by linarith
  have hK₁ : 0 < C₁+|k₁|+2 := by positivity
  have hK₂ : 0 < C₂+|k₂|+2 := by positivity
  let eps₀ := min 1 (min ((k₂-k₁)/(C₁+C₂+2))
    (min (1/(4*G)) (min (r/(C₁+|k₁|+2)) (r/(C₂+|k₂|+2)))))
  have heps₀ : 0 < eps₀ := by
    dsimp [eps₀]
    exact lt_min zero_lt_one (lt_min (div_pos (sub_pos.mpr hk) hD)
      (lt_min (div_pos zero_lt_one (mul_pos (by norm_num) hG))
        (lt_min (div_pos hr hK₁) (div_pos hr hK₂))))
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps0
  rcases lt_min_iff.mp heps0 with ⟨heps1, heps0⟩
  rcases lt_min_iff.mp heps0 with ⟨hepsSep, heps0⟩
  rcases lt_min_iff.mp heps0 with ⟨hepsInv, heps0⟩
  rcases lt_min_iff.mp heps0 with ⟨hepsRad₁, hepsRad₂⟩
  obtain ⟨e₁, he₁, herr₁⟩ := exists_spectralPoint_near_compressedEigenvalue
    A hA hcompact lam B hB x₁ hx₁ k₁ eps heps.ne' hc₁
  obtain ⟨e₂, he₂, herr₂⟩ := exists_spectralPoint_near_compressedEigenvalue
    A hA hcompact lam B hB x₂ hx₂ k₂ eps heps.ne' hc₂
  have hnear₁ : |e₁-lam| < r := secondOrder_point_in_window lam eps k₁ C₁ r e₁ heps heps1 hC₁
    ((lt_div_iff₀ hK₁).mp hepsRad₁) herr₁
  have hnear₂ : |e₂-lam| < r := secondOrder_point_in_window lam eps k₂ C₂ r e₂ heps heps1 hC₂
    ((lt_div_iff₀ hK₂).mp hepsRad₂) herr₂
  have hsep : eps^2*(C₁+C₂+2) < eps*(k₂-k₁) := by
    have h := (lt_div_iff₀ hD).mp hepsSep
    nlinarith [mul_pos heps (sub_pos.mpr h)]
  have hupper := (abs_lt.mp herr₁).2
  have hlower := (abs_lt.mp herr₂).1
  change e₁-(lam+eps*k₁) < eps^2*(C₁+1) at hupper
  change -(eps^2*(C₂+1)) < e₂-(lam+eps*k₂) at hlower
  have he12 : e₁ < e₂ := by nlinarith
  have hsmall : L*(r+|eps| * ‖B‖) < 1 := by
    have hInv : eps*(4*G) < 1 := (lt_div_iff₀ (mul_pos (by norm_num) hG)).mp hepsInv
    have hLG : L*‖B‖ ≤ G := by dsimp [G]; nlinarith [norm_nonneg B]
    have hLepsB : L*(eps*‖B‖) < 1/4 := by
      nlinarith [mul_le_mul_of_nonneg_left hLG heps.le]
    rw [abs_of_pos heps]
    change L*r < 1/2 at hrsmall
    nlinarith
  have hsimple := two_nearby_eigenvalues_simple A hA hcompact B hB eps lam r e₁ e₂ hr.le
    hsmall hrank he₁ he₂ he12.ne hnear₁.le hnear₂.le
  refine ⟨e₁, e₂, he12, hnear₁, hnear₂, he₁, he₂, hsimple.1, hsimple.2, ?_⟩
  exact rankTwoCluster_has_only_two_spectral_values A hA hcompact B hB eps lam r e₁ e₂ hr.le
    hsmall hrank he₁ he₂ he12.ne hnear₁.le hnear₂.le

theorem nonscalar_rankTwo_split_in_window
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (lam : ℝ) (B : H →L[ℂ] H) (hB : ∀ x y, inner ℂ (B x) y = inner ℂ x (B y))
    (hnonscalar : ¬∃ k : ℝ, ∀ x : eigenKernel A (lam : ℂ),
      eigenCompression A hA (lam : ℂ) B x = (k : ℂ) • x)
    (hrank : Module.finrank ℂ (eigenKernel A (lam : ℂ)) ≤ 2)
    (r : ℝ) (hr : 0 < r) (hrsmall : eigenComplementInverseNorm A hA (lam : ℂ) * r < 1/2) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ eps : ℝ, 0 < eps → eps < eps₀ →
      ∃ e₁ e₂ : ℝ, e₁ < e₂ ∧ |e₁-lam| < r ∧ |e₂-lam| < r ∧
        e₁ ∈ (realPerturbedOperator A B eps).realSpectrum ∧
        e₂ ∈ (realPerturbedOperator A B eps).realSpectrum ∧
        Module.finrank ℂ (eigenKernel (realPerturbedOperator A B eps) (e₁ : ℂ)) = 1 ∧
        Module.finrank ℂ (eigenKernel (realPerturbedOperator A B eps) (e₂ : ℂ)) = 1 ∧
        (∀ e ∈ (realPerturbedOperator A B eps).realSpectrum,
          |e-lam| ≤ r → e=e₁ ∨ e=e₂) := by
  haveI := eigenKernel_finiteDimensional A hcompact (lam : ℂ)
  obtain ⟨k₁, k₂, hk, x₁, x₂, hx₁, hx₂, he₁, he₂⟩ :=
    exists_distinct_eigenvectors_of_not_scalar (eigenCompression A hA (lam : ℂ) B)
      (eigenCompression_symmetric A hA (lam : ℂ) B hB) hnonscalar
  have hc₁ : eigenKernelProjection A hA (lam : ℂ) (B x₁) = (k₁ : ℂ) • (x₁ : H) := by
    rw [← eigenCompression_apply_coe]
    exact congrArg (fun u : eigenKernel A (lam : ℂ) => (u : H)) he₁
  have hc₂ : eigenKernelProjection A hA (lam : ℂ) (B x₂) = (k₂ : ℂ) • (x₂ : H) := by
    rw [← eigenCompression_apply_coe]
    exact congrArg (fun u : eigenKernel A (lam : ℂ) => (u : H)) he₂
  exact compressed_rankTwo_split_in_window A hA hcompact lam B hB x₁ x₂
    (by intro h; exact hx₁ (Subtype.ext h)) (by intro h; exact hx₂ (Subtype.ext h))
    k₁ k₂ hk hc₁ hc₂ hrank r hr hrsmall

end Cantor.Operators

#print axioms Cantor.Operators.compressed_rankTwo_split_in_window
#print axioms Cantor.Operators.nonscalar_rankTwo_split_in_window
