module

public import Cantor.InverseSpectral.DirectCauchy.TraceExtension

/-! # Full-real-line vertical traces from actual carrier vertical traces

This adapts TraceExtension by AI agent /root/cover_asymptotics. On the
carrier the given vertical limits are used directly; in each gap actual
holomorphic continuity supplies the limit. No full-half-plane limit
condition is substituted for a vertical or nontangential trace.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem full_line_upper_trace_of_vertical_carrier {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsClosed K) (hhol : DifferentiableOn ℂ F (realCarrier K)ᶜ) {plus : ℝ→ℂ}
    (hplus : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (plus x))) :
    ∀ᵐx : ℝ,Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (fullBoundaryTrace K F plus x)) := by
  have hae := (ae_restrict_iff' hK.measurableSet).mp hplus
  filter_upwards [hae] with x hx
  by_cases hxin : x∈K
  · simpa only [fullBoundaryTrace,if_pos hxin] using! hx hxin
  · have hnot : (x:ℂ)∈(realCarrier K)ᶜ := by
      intro h
      exact hxin (by simpa only [Complex.ofReal_re] using h.2)
    have hc : ContinuousAt F (x:ℂ) :=
      (hhol.differentiableAt ((isClosed_realCarrier hK).isOpen_compl.mem_nhds hnot)).continuousAt
    have ht := hc.tendsto.comp ((tendsto_upper_vertical x).mono_right nhdsWithin_le_nhds)
    simpa only [fullBoundaryTrace,if_neg hxin,Function.comp_def] using! ht

theorem full_line_lower_trace_of_vertical_carrier {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsClosed K) (hhol : DifferentiableOn ℂ F (realCarrier K)ᶜ) {minus : ℝ→ℂ}
    (hminus : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)-(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (minus x))) :
    ∀ᵐx : ℝ,Tendsto (fun y : ℝ => F ((x:ℂ)-(y:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (fullBoundaryTrace K F minus x)) := by
  have hae := (ae_restrict_iff' hK.measurableSet).mp hminus
  filter_upwards [hae] with x hx
  by_cases hxin : x∈K
  · simpa only [fullBoundaryTrace,if_pos hxin] using! hx hxin
  · have hnot : (x:ℂ)∈(realCarrier K)ᶜ := by
      intro h
      exact hxin (by simpa only [Complex.ofReal_re] using h.2)
    have hc : ContinuousAt F (x:ℂ) :=
      (hhol.differentiableAt ((isClosed_realCarrier hK).isOpen_compl.mem_nhds hnot)).continuousAt
    have ht := hc.tendsto.comp ((tendsto_lower_vertical x).mono_right nhdsWithin_le_nhds)
    simpa only [fullBoundaryTrace,if_neg hxin,Function.comp_def] using! ht

#print axioms full_line_upper_trace_of_vertical_carrier
#print axioms full_line_lower_trace_of_vertical_carrier

end Cantor.InverseSpectral.DirectCauchy
