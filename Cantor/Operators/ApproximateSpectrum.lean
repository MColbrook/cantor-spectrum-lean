module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation

/-! A genuinely small unbounded-operator residual gives a genuinely nearby
real spectral point. The proof uses the actual canonical PVM spectral-gap
norm bound, with no supplied approximate-eigenvalue oracle. -/

public section

namespace Cantor.Operators

open Set MeasureTheory TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_realSpectrum_abs_sub_lt_of_residual_lt (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (x : A.domain) (c r : ℝ)
    (hresidual : ‖A x - (c : ℂ) • (x : H)‖ < r * ‖(x : H)‖) :
    ∃ energy ∈ A.realSpectrum, |energy - c| < r := by
  classical
  by_contra hn
  push Not at hn
  have hgap : (A.spectralPVM hA).proj (Ioo (c-r) (c+r)) measurableSet_Ioo = 0 := by
    apply hA.spectralPVM_proj_eq_zero_of_forall_mem_resolventSet measurableSet_Ioo
    intro energy henergy
    have hnot : (energy : ℂ) ∉ A.spectrum := by
      intro hs
      have h := hn energy (LinearPMap.mem_realSpectrum_iff.mpr hs)
      have habs : |energy - c| < r :=
        abs_lt.mpr ⟨by linarith [henergy.1], by linarith [henergy.2]⟩
      exact not_lt_of_ge h habs
    exact Classical.not_not.mp ((A.mem_spectrum_iff _).not.mp hnot)
  have hbound : r * ‖(x : H)‖ ≤ ‖(c : ℂ) • (x : H) - A x‖ := by
    apply hA.mul_norm_le_norm_smul_sub_of_mem_range_spectralPVM_proj MeasurableSet.univ
    · simpa only [univ_inter] using hgap
    · refine ⟨(x : H), ?_⟩
      simp only [ProjValMeasure.proj_univ, ContinuousLinearMap.coe_id, LinearMap.id_apply]
  rw [norm_sub_rev] at hbound
  exact not_lt_of_ge hbound hresidual

end Cantor.Operators

#print axioms Cantor.Operators.exists_realSpectrum_abs_sub_lt_of_residual_lt
