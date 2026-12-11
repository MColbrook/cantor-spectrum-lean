module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyClass
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-! # Actual holomorphy of a supported finite-measure Cauchy transform

The closed support inclusion is derived from the actual measure support.
The canonical off-support complex derivative gives holomorphy on the
entire carrier complement, including real gaps and the lower half-plane.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary

theorem differentiableOn_cauchy_of_closed_carrier_support {K : Set ℝ} (hK : IsClosed K)
    (rho : Measure ℝ) [IsFiniteMeasure rho] (hrho : rho Kᶜ=0) :
    DifferentiableOn ℂ (resolventTransform rho) (realCarrier K)ᶜ := by
  have hs : rho.support⊆K := Measure.support_subset_of_isClosed hK (ae_iff.mpr hrho)
  intro z hz
  have hoff : z∉algebraMap ℝ ℂ '' rho.support := by
    rintro ⟨t,ht,heq⟩
    change (t:ℂ)=z at heq
    apply hz
    rw [←heq]
    exact ⟨by simp,hs ht⟩
  exact (hasDerivAt_resolventTransform (μ:=rho) z hoff).differentiableAt.differentiableWithinAt

#print axioms differentiableOn_cauchy_of_closed_carrier_support

end Cantor.InverseSpectral.DirectCauchy
