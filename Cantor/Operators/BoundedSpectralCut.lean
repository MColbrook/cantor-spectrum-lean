module

public import Cantor.Operators.ApproximateSpectrum
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral

/-! Genuine bounded PVM spectral cuts lie in the actual unbounded domain,
and the operator has the sharp cutoff norm bound on their whole range. -/

@[expose] public noncomputable section

namespace Cantor.Operators

open TauCeti MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def boundedSpectralCut (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r : ℝ) : H →L[ℂ] H :=
  (A.spectralPVM hA).proj {s : ℝ | ‖(s : ℂ)‖ ≤ r}
    (measurableSet_le Complex.measurable_ofReal.norm measurable_const)

def boundedSpectralCutAction (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r : ℝ) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral
    (BoundedBorelFunction.truncate (fun s : ℝ => (s : ℂ)) Complex.measurable_ofReal r)

theorem boundedSpectralCut_mem_graph (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (r : ℝ) (x : H) :
    (boundedSpectralCut A hA r x, boundedSpectralCutAction A hA r x) ∈ A.graph := by
  let P := A.spectralPVM hA
  have heq : P.spectralIntegral (fun s : ℝ => (s : ℂ)) Complex.measurable_ofReal = A :=
    hA.spectralIntegral_ofReal_spectralPVM
  have hgraph := congrArg LinearPMap.graph heq
  rw [← hgraph]
  have hmem := P.proj_norm_le_mem_spectralIntegral_domain Complex.measurable_ofReal r x
  have hval := P.spectralIntegral_proj_norm_le_eq_integral_truncate Complex.measurable_ofReal r x
  convert (P.spectralIntegral (fun s : ℝ => (s : ℂ)) Complex.measurable_ofReal).mem_graph
    ⟨boundedSpectralCut A hA r x, hmem⟩ using 1
  apply Prod.ext
  · rfl
  · exact hval.symm

theorem boundedSpectralCutRange_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r : ℝ) :
    (boundedSpectralCut A hA r).range ≤ A.domain := by
  rintro x ⟨y, rfl⟩
  exact A.mem_domain_of_mem_graph (boundedSpectralCut_mem_graph A hA r y)

theorem boundedSpectralCutAction_norm_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : 0 ≤ r) : ‖boundedSpectralCutAction A hA r‖ ≤ r :=
  (NonUnitalStarAlgHom.norm_apply_le (A.spectralPVM hA).integral _).trans
    (BoundedBorelFunction.norm_truncate_le Complex.measurable_ofReal hr)

theorem boundedSpectralCutRange_norm_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : 0 ≤ r) (x : (boundedSpectralCut A hA r).range) :
    ‖A ⟨(x : H), boundedSpectralCutRange_domain A hA r x.2⟩‖ ≤ r * ‖(x : H)‖ := by
  have hpx : boundedSpectralCut A hA r x = (x : H) := by
    obtain ⟨y, hy⟩ := x.2
    rw [← hy]
    exact (A.spectralPVM hA).proj_apply_proj _ _ _
  have hg := boundedSpectralCut_mem_graph A hA r (x : H)
  rw [hpx] at hg
  have hact := A.mem_graph_snd_inj
    (A.mem_graph ⟨(x : H), boundedSpectralCutRange_domain A hA r x.2⟩) hg rfl
  rw [hact]
  exact ((boundedSpectralCutAction A hA r).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (boundedSpectralCutAction_norm_le A hA r hr) (norm_nonneg _))

end Cantor.Operators

#print axioms Cantor.Operators.boundedSpectralCutRange_domain
#print axioms Cantor.Operators.boundedSpectralCutRange_norm_le
