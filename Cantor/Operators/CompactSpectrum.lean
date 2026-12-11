module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping
public import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Actual compact-resolvent spectral points are actual eigenvalues

The proof applies spectral mapping to a genuine compact resolvent, obtains
a bounded-operator eigenvector by the compact Fredholm theorem, and recovers
membership in the exact unbounded operator domain from the resolvent range.
No self-adjointness or eigenfunction existence oracle is required.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

theorem mem_spectrum_iff_eigenvector_of_hasCompactResolvent (A : H →ₗ.[ℂ] H)
    (hcompact : A.HasCompactResolvent) (c : ℂ) :
    c ∈ A.spectrum ↔ ∃ x : A.domain, (x : H) ≠ 0 ∧ A x = c • (x : H) := by
  constructor
  · intro hc
    obtain ⟨z, hz, hK⟩ := _root_.LinearPMap.hasCompactResolvent_def.mp hcompact
    have hzc : z - c ≠ 0 := by
      intro h
      have h' : z = c := sub_eq_zero.mp h
      apply (_root_.LinearPMap.mem_spectrum_iff A c).mp hc
      simpa only [h'] using hz
    let μ : ℂ := (z - c)⁻¹
    have hμ : μ ≠ 0 := inv_ne_zero hzc
    have hmap : z - μ⁻¹ = c := by
      dsimp [μ]
      rw [inv_inv]
      abel
    have hspec : μ ∈ spectrum ℂ (A.resolvent z) := by
      by_contra hn
      have hres := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz hμ).mp hn
      rw [hmap] at hres
      exact (_root_.LinearPMap.mem_spectrum_iff A c).mp hc hres
    have heig : Module.End.HasEigenvalue (A.resolvent z : Module.End ℂ H) μ :=
      (hK.hasEigenvalue_iff_mem_spectrum hμ).mpr hspec
    obtain ⟨y, hy⟩ := heig.exists_hasEigenvector
    have hyEq : A.resolvent z y = μ • y := hy.apply_eq_smul
    have hyrepr : μ⁻¹ • (A.resolvent z y) = y := by
      rw [hyEq, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have hyDom : y ∈ A.domain :=
      hyrepr ▸ A.domain.smul_mem μ⁻¹ (_root_.LinearPMap.resolvent_mem_domain hz y)
    refine ⟨⟨y, hyDom⟩, hy.2, ?_⟩
    have hRA : (⟨A.resolvent z y, _root_.LinearPMap.resolvent_mem_domain hz y⟩ : A.domain) =
        μ • (⟨y, hyDom⟩ : A.domain) := Subtype.ext hyEq
    have hAx := _root_.LinearPMap.apply_resolvent hz y
    rw [hRA] at hAx
    change A.toFun (μ • (⟨y, hyDom⟩ : A.domain)) = z • A.resolvent z y - y at hAx
    rw [map_smul, hyEq] at hAx
    calc
      A ⟨y, hyDom⟩ = μ⁻¹ • (μ • A ⟨y, hyDom⟩) := by
        rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • (z • (μ • y) - y) := congrArg (fun v : H => μ⁻¹ • v) hAx
      _ = (z - μ⁻¹) • y := by
        simp only [smul_sub, smul_smul]
        rw [← sub_smul]
        congr 1
        rw [mul_comm z μ, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
      _ = c • y := by rw [hmap]
  · rintro ⟨x, hx0, hAx⟩
    apply (_root_.LinearPMap.mem_spectrum_iff A c).mpr
    intro hres
    have h := _root_.LinearPMap.resolvent_smul_sub_apply hres x
    rw [hAx, sub_self, map_zero] at h
    exact hx0 h.symm

end Cantor.Operators

#print axioms Cantor.Operators.mem_spectrum_iff_eigenvector_of_hasCompactResolvent
