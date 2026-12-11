module

public import Cantor.InverseSpectral.Comb.VaryingFinite.QuarterClosure
public import Mathlib.Topology.ExtendFrom

/-! # Constructed punctured quarter-disk extension from actual side limits

Genuine full limits on the two open axes construct a continuous real
boundary extension. Bounds on the actual interior inverse pass to these
limits. The corner remains excluded and no corner value is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric
open scoped Topology

theorem exists_quarter_axis_extension {f : ℂ → ℂ} {R M : ℝ}
    (hfd : DifferentiableOn ℂ f (openQuarterDisk R))
    (haxis : ∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 →
      ∃ v : ℝ, Tendsto f (𝓝[openQuarterDisk R] z) (𝓝 (v:ℂ)))
    (hbound : ∀ z ∈ openQuarterDisk R, ‖f z‖ ≤ M) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedQuarterPunctured R) ∧
      DifferentiableOn ℂ F (openQuarterDisk R) ∧
      EqOn F f (openQuarterDisk R) ∧
      (∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 → (F z).im = 0) ∧
      (∀ z ∈ closedQuarterPunctured R, ‖F z‖ ≤ M) := by
  let F := extendFrom (openQuarterDisk R) f
  have hclosure (z : ℂ) (hz : z ∈ closedQuarterPunctured R) : z ∈ closure (openQuarterDisk R) :=
    mem_closure_openQuarterDisk hz.1 hz.2.1 hz.2.2.1
  have hlim (z : ℂ) (hz : z ∈ closedQuarterPunctured R) :
      ∃ v : ℂ, Tendsto f (𝓝[openQuarterDisk R] z) (𝓝 v) := by
    by_cases haxisz : z.im = 0 ∨ z.re = 0
    · obtain ⟨v,hv⟩ := haxis z hz haxisz
      exact ⟨v,hv⟩
    · have hpos : z ∈ openQuarterDisk R :=
        ⟨hz.1,lt_of_le_of_ne hz.2.1 (Ne.symm (not_or.mp haxisz).2),
          lt_of_le_of_ne hz.2.2.1 (Ne.symm (not_or.mp haxisz).1)⟩
      exact ⟨f z,(hfd.differentiableAt ((isOpen_openQuarterDisk R).mem_nhds hpos)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds⟩
  have heq : EqOn F f (openQuarterDisk R) :=
    fun z hz => extendFrom_extends hfd.continuousOn z hz
  have hfc : ContinuousOn F (closedQuarterPunctured R) :=
    continuousOn_extendFrom hclosure hlim
  refine ⟨F,hfc,hfd.congr heq,heq,?_,?_⟩
  · intro z hz hzi
    obtain ⟨v,hv⟩ := haxis z hz hzi
    have hF : F z = (v:ℂ) := extendFrom_eq (hclosure z hz) hv
    rw [hF]
    exact Complex.ofReal_im v
  · intro z hz
    obtain ⟨v,hv⟩ := hlim z hz
    haveI : (𝓝[openQuarterDisk R] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclosure z hz)
    have hF : F z = v := extendFrom_eq (hclosure z hz) hv
    rw [hF]
    apply le_of_tendsto hv.norm
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hbound w hw

#print axioms exists_quarter_axis_extension

end Cantor.InverseSpectral.Comb
