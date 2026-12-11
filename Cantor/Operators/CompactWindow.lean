module

public import Cantor.Operators.CompactSpectrum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation

/-! An actual compact-resolvent operator has only finitely many spectral
values in every bounded energy window. The argument maps its spectrum to
the spectrum of a genuine compact resolvent, uniformly away from zero. -/

@[expose] public noncomputable section

namespace Cantor.Operators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

theorem finite_spectrum_norm_le_of_hasCompactResolvent (A : H →ₗ.[ℂ] H)
    (hcompact : A.HasCompactResolvent) (M : ℝ) :
    {c : ℂ | c ∈ A.spectrum ∧ ‖c‖ ≤ M}.Finite := by
  obtain ⟨z, hz, hK⟩ := _root_.LinearPMap.hasCompactResolvent_def.mp hcompact
  let R : ℝ := ‖z‖ + max M 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hfinite := hK.finite_spectrum_norm_ge (inv_pos.mpr hR)
  apply Set.Finite.of_injOn (f := fun c : ℂ => (z - c)⁻¹) (t :=
    {μ : ℂ | μ ∈ spectrum ℂ (A.resolvent z) ∧ R⁻¹ ≤ ‖μ‖}) ?_ ?_ hfinite
  · intro c hc
    have hzc : z - c ≠ 0 := by
      intro h
      have h' : z = c := sub_eq_zero.mp h
      apply (_root_.LinearPMap.mem_spectrum_iff A c).mp hc.1
      simpa only [h'] using hz
    have hμ : (z - c)⁻¹ ≠ 0 := inv_ne_zero hzc
    refine ⟨?_, ?_⟩
    · by_contra hn
      have hres := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz hμ).mp hn
      have hmap : z - ((z - c)⁻¹)⁻¹ = c := by rw [inv_inv]; abel
      rw [hmap] at hres
      exact (_root_.LinearPMap.mem_spectrum_iff A c).mp hc.1 hres
    · have hnorm : ‖z - c‖ ≤ R := by
        dsimp [R]
        have h₁ := norm_sub_le z c
        have h₂ : M ≤ max M 0 := le_max_left _ _
        linarith [hc.2]
      simpa only [one_div, norm_inv] using
        (one_div_le_one_div_of_le (norm_pos_iff.mpr hzc) hnorm)
  · intro c _ d _ h
    have h' : z - c = z - d := inv_injective h
    linear_combination -h'

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem finite_realSpectrum_Icc_of_hasCompactResolvent (A : K →ₗ.[ℂ] K)
    (hcompact : A.HasCompactResolvent) (a b : ℝ) :
    (Set.Icc a b ∩ A.realSpectrum).Finite := by
  have hfinite := finite_spectrum_norm_le_of_hasCompactResolvent A hcompact (|a| + |b| + 1)
  apply Set.Finite.of_injOn (f := Complex.ofReal)
    (t := {c : ℂ | c ∈ A.spectrum ∧ ‖c‖ ≤ |a| + |b| + 1}) ?_ ?_ hfinite
  · intro c hc
    refine ⟨_root_.LinearPMap.mem_realSpectrum_iff.mp hc.2, ?_⟩
    have hcabs : |c| ≤ |a| + |b| + 1 := by
      apply abs_le.mpr
      constructor
      · linarith [hc.1.1, neg_abs_le a, abs_nonneg b]
      · linarith [hc.1.2, le_abs_self b, abs_nonneg a]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hcabs
  · intro c _ d _ h
    exact Complex.ofReal_injective h

end Cantor.Operators

#print axioms Cantor.Operators.finite_spectrum_norm_le_of_hasCompactResolvent
#print axioms Cantor.Operators.finite_realSpectrum_Icc_of_hasCompactResolvent
