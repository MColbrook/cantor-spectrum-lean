module

public import Cantor.InverseSpectral.DirectCauchy.GlobalRadialHardy

/-! # The actual full-line traces of a Denjoy differential

On the complement of the compact carrier, the full-line boundary value
is the value of the holomorphic function itself. The stipulated almost
everywhere upper/lower traces on the carrier therefore extend to actual
almost everywhere vertical limits on the entire real line. No global
trace or continuity hypothesis is added to the differential class.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

def fullBoundaryTrace (K : Set ℝ) (F : ℂ→ℂ) (trace : ℝ→ℂ) (x : ℝ) : ℂ := by
  classical
  exact if x∈K then trace x else F (x:ℂ)

theorem tendsto_upper_vertical (x : ℝ) :
    Tendsto (fun y : ℝ => (x:ℂ)+(y:ℂ)*I) (𝓝[>] 0)
      (𝓝[upperHalfPlaneSet] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun y : ℝ => (x:ℂ)+(y:ℂ)*I) := by fun_prop
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using hy

theorem tendsto_lower_vertical (x : ℝ) :
    Tendsto (fun y : ℝ => (x:ℂ)-(y:ℂ)*I) (𝓝[>] 0)
      (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun y : ℝ => (x:ℂ)-(y:ℂ)*I) := by fun_prop
    simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using hy

theorem DenjoyHardyDifferential.full_upper_trace {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsClosed K) (hF : DenjoyHardyDifferential K F) {plus : ℝ→ℂ}
    (hplus : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (plus x))) :
    ∀ᵐx : ℝ,Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (fullBoundaryTrace K F plus x)) := by
  have hae : ∀ᵐx : ℝ,x∈K →
      Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (plus x)) :=
    (ae_restrict_iff' hK.measurableSet).mp hplus
  filter_upwards [hae] with x hx
  by_cases hxin : x∈K
  · simpa only [fullBoundaryTrace,if_pos hxin,Function.comp_def] using! (hx hxin).comp (tendsto_upper_vertical x)
  · have hnot : (x:ℂ)∈(realCarrier K)ᶜ := by
      intro h
      exact hxin (by simpa only [Complex.ofReal_re] using h.2)
    have hc : ContinuousAt F (x:ℂ) :=
      (hF.holomorphic.differentiableAt ((isClosed_realCarrier hK).isOpen_compl.mem_nhds hnot)).continuousAt
    have ht := hc.tendsto.comp ((tendsto_upper_vertical x).mono_right nhdsWithin_le_nhds)
    simpa only [fullBoundaryTrace,if_neg hxin,Function.comp_def] using! ht

theorem DenjoyHardyDifferential.full_lower_trace {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsClosed K) (hF : DenjoyHardyDifferential K F) {minus : ℝ→ℂ}
    (hminus : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto F (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 (minus x))) :
    ∀ᵐx : ℝ,Tendsto (fun y : ℝ => F ((x:ℂ)-(y:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (fullBoundaryTrace K F minus x)) := by
  have hae : ∀ᵐx : ℝ,x∈K →
      Tendsto F (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 (minus x)) :=
    (ae_restrict_iff' hK.measurableSet).mp hminus
  filter_upwards [hae] with x hx
  by_cases hxin : x∈K
  · simpa only [fullBoundaryTrace,if_pos hxin,Function.comp_def] using! (hx hxin).comp (tendsto_lower_vertical x)
  · have hnot : (x:ℂ)∈(realCarrier K)ᶜ := by
      intro h
      exact hxin (by simpa only [Complex.ofReal_re] using h.2)
    have hc : ContinuousAt F (x:ℂ) :=
      (hF.holomorphic.differentiableAt ((isClosed_realCarrier hK).isOpen_compl.mem_nhds hnot)).continuousAt
    have ht := hc.tendsto.comp ((tendsto_lower_vertical x).mono_right nhdsWithin_le_nhds)
    simpa only [fullBoundaryTrace,if_neg hxin,Function.comp_def] using! ht

#print axioms tendsto_upper_vertical
#print axioms tendsto_lower_vertical
#print axioms DenjoyHardyDifferential.full_upper_trace
#print axioms DenjoyHardyDifferential.full_lower_trace

end Cantor.InverseSpectral.DirectCauchy
