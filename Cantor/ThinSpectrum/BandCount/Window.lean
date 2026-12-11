module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral

/-! # Genuine bounded-energy spectral windows

The actual spectral projection range lies in the actual operator domain,
and the operator has norm at most R on this range. All statements concern
the canonical PVM of an arbitrary actual self-adjoint operator.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.BandCount

open TauCeti MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def window (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (R : ℝ) : H →L[ℂ] H :=
  (A.spectralPVM hA).proj {s : ℝ | ‖(s:ℂ)‖ ≤ R}
    (measurableSet_le Complex.measurable_ofReal.norm measurable_const)

theorem window_fixed_of_mem_range (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (R : ℝ) {x : H} (hx : x∈(window A hA R).range) : window A hA R x=x := by
  obtain ⟨y,rfl⟩ := hx
  change ((A.spectralPVM hA).proj _ _) (((A.spectralPVM hA).proj _ _) y)=_
  rw [← mul_apply_eq_comp,
    ProjValMeasure.proj_mul_eq_left_of_subset _ (Subset.refl _)]
  rfl

theorem window_graph (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (R : ℝ) (x : H) :
    (window A hA R x,(A.spectralPVM hA).integral
      (BoundedBorelFunction.truncate (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal R) x)
        ∈ A.graph := by
  let P := A.spectralPVM hA
  have heq : P.spectralIntegral (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal=A :=
    hA.spectralIntegral_ofReal_spectralPVM
  have hmem := P.proj_norm_le_mem_spectralIntegral_domain Complex.measurable_ofReal R x
  have hval := P.spectralIntegral_proj_norm_le_eq_integral_truncate Complex.measurable_ofReal R x
  have hgraph : (window A hA R x,P.integral
      (BoundedBorelFunction.truncate (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal R) x)
      ∈ (P.spectralIntegral (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal).graph := by
    convert (P.spectralIntegral (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal).mem_graph
      ⟨window A hA R x,hmem⟩ using 1
    exact Prod.ext rfl hval.symm
  simpa only [heq] using hgraph

theorem window_mem_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (R : ℝ)
    {x : H} (hx : x∈(window A hA R).range) : x∈A.domain := by
  have hgraph := window_graph A hA R x
  rw [window_fixed_of_mem_range A hA R hx] at hgraph
  exact A.mem_domain_of_mem_graph hgraph

theorem window_action_norm_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {R : ℝ}
    (hR : 0 ≤ R) {x : H} (hx : x∈(window A hA R).range) :
    ‖A ⟨x,window_mem_domain A hA R hx⟩‖ ≤ R*‖x‖ := by
  let P := A.spectralPVM hA
  let f := BoundedBorelFunction.truncate (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal R
  have hgraph := window_graph A hA R x
  rw [window_fixed_of_mem_range A hA R hx] at hgraph
  have hval := (A.image_iff (window_mem_domain A hA R hx)).mpr hgraph
  rw [← hval]
  have hnorm : ‖P.integral f‖ ≤ R := P.norm_integral_le hR (fun s =>
    (f.norm_coe_le_norm s).trans (BoundedBorelFunction.norm_truncate_le Complex.measurable_ofReal hR))
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))

#print axioms window_mem_domain
#print axioms window_action_norm_le

end Cantor.ThinSpectrum.BandCount
