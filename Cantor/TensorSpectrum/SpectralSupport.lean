module

public import Cantor.TensorSpectrum.SpectralConvolution
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectrumOf
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation
public import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-! # The actual resolvent spectrum and spectral-measure neighbourhoods -/

public section

namespace Cantor.TensorSpectrum

open Set MeasureTheory TauCeti Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- A real point belongs to the actual operator spectrum exactly when every
open interval about it is charged by a diagonal canonical spectral measure. -/
theorem mem_realSpectrum_iff_diag_intervals (hA : IsSelfAdjoint A) (c : ℝ) :
    c ∈ A.realSpectrum ↔ ∀ r : ℝ, 0<r →
      ∃ x : H, 0 < (A.spectralPVM hA).diag x (Ioo (c-r) (c+r)) := by
  classical
  constructor
  · intro hc r hr
    by_contra hn
    push Not at hn
    have hzero : ∀ x : H, (A.spectralPVM hA).diag x (Ioo (c-r) (c+r)) = 0 :=
      fun x => le_antisymm (hn x) zero_le
    have hproj := ((A.spectralPVM hA).proj_eq_zero_iff_forall_diag_apply_eq_zero
      _ measurableSet_Ioo).mpr hzero
    have hres : (c:ℂ) ∈ A.resolventSet := hA.mem_resolventSet_of_norm_le hr (fun x => by
      apply hA.mul_norm_le_norm_smul_sub_of_mem_range_spectralPVM_proj MeasurableSet.univ
      · simpa only [univ_inter] using hproj
      · refine ⟨(x:H),?_⟩
        simp only [ProjValMeasure.proj_univ,ContinuousLinearMap.coe_id,LinearMap.id_apply])
    exact (A.mem_spectrum_iff _).mp (LinearPMap.mem_realSpectrum_iff.mp hc) hres
  · intro hdiag
    by_contra hc
    have hres : (c:ℂ) ∈ A.resolventSet := by
      have hn : (c:ℂ) ∉ A.spectrum := fun h => hc (LinearPMap.mem_realSpectrum_iff.mpr h)
      exact Classical.not_not.mp ((A.mem_spectrum_iff _).not.mp hn)
    have hopen : IsOpen {s : ℝ | (s:ℂ) ∈ A.resolventSet} :=
      A.isOpen_resolventSet.preimage Complex.continuous_ofReal
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen c hres
    have hproj : (A.spectralPVM hA).proj (Ioo (c-r) (c+r)) measurableSet_Ioo = 0 := by
      apply hA.spectralPVM_proj_eq_zero_of_forall_mem_resolventSet measurableSet_Ioo
      intro s hs
      apply hball
      rw [Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    obtain ⟨x,hx⟩ := hdiag r hr
    have hz := ((A.spectralPVM hA).proj_eq_zero_iff_forall_diag_apply_eq_zero
      _ measurableSet_Ioo).mp hproj x
    exact (ne_of_gt hx) hz

/-- The canonical PVM's support, tested on all vectors, is the genuine real
resolvent spectrum. -/
theorem realSpectrum_eq_spectrumOf (hA : IsSelfAdjoint A) :
    A.realSpectrum = (A.spectralPVM hA).spectrumOf (fun _ => True) := by
  ext c
  rw [mem_realSpectrum_iff_diag_intervals hA,
    ProjValMeasure.mem_spectrumOf_iff_forall_Ioo]
  simp only [true_and]

theorem support_diag_subset_realSpectrum (hA : IsSelfAdjoint A) (x : H) :
    ((A.spectralPVM hA).diag x).support ⊆ A.realSpectrum := by
  rw [realSpectrum_eq_spectrumOf hA]
  exact ProjValMeasure.support_diag_subset_spectrumOf trivial

theorem diag_ae_mem_realSpectrum (hA : IsSelfAdjoint A) (x : H) :
    ∀ᵐ s ∂(A.spectralPVM hA).diag x, s ∈ A.realSpectrum := by
  have hs : ∀ᵐ s ∂(A.spectralPVM hA).diag x,
      s ∈ ((A.spectralPVM hA).diag x).support := Measure.support_mem_ae
  exact hs.mono (fun _ h => support_diag_subset_realSpectrum hA x h)

theorem isClosed_realSpectrum (hA : IsSelfAdjoint A) : IsClosed A.realSpectrum := by
  rw [realSpectrum_eq_spectrumOf hA]
  exact ProjValMeasure.isClosed_spectrumOf _ _

theorem realSpectrum_subset_of_diag_conull (hA : IsSelfAdjoint A) {C : Set ℝ}
    (hC : IsClosed C) (hconull : ∀ x, (A.spectralPVM hA).diag x Cᶜ = 0) :
    A.realSpectrum ⊆ C := by
  intro c hc
  by_contra hn
  rw [realSpectrum_eq_spectrumOf hA] at hc
  obtain ⟨x,_hx,hpos⟩ := ProjValMeasure.mem_spectrumOf_iff.mp hc Cᶜ
    (hC.isOpen_compl.mem_nhds hn)
  exact (ne_of_gt hpos) (hconull x)

#print axioms mem_realSpectrum_iff_diag_intervals
#print axioms realSpectrum_eq_spectrumOf
#print axioms diag_ae_mem_realSpectrum

end Cantor.TensorSpectrum
