module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Bounded

/-! # Harmonic pullback by an actual analytic map

This local argument constructs the canonical holomorphic function whose
real part is the given harmonic function on a small ball. It therefore
does not assume any global harmonic conjugate or map injectivity.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.HomogeneousPW

open Set Metric Filter InnerProductSpace Complex
open scoped Topology

theorem harmonicAt_comp_analyticAt {u : ℂ→ℝ} {f : ℂ→ℂ} {x : ℂ}
    (hu : HarmonicAt u (f x)) (hf : AnalyticAt ℂ f x) :
    HarmonicAt (fun z=>u (f z)) x := by
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hu.eventually
  obtain ⟨F,hF,hFeq⟩:=(show HarmonicOnNhd u (ball (f x) r) from hball).exists_analyticOnNhd_ball_re_eq
  have hcomp : AnalyticAt ℂ (fun z=>F (f z)) x := (hF (f x) (mem_ball_self hr)).comp hf
  have heq : (fun z=>(F (f z)).re)=ᶠ[𝓝 x](fun z=>u (f z)) := by
    filter_upwards [hf.continuousAt.eventually (ball_mem_nhds (f x) hr)] with z hz
    exact hFeq hz
  exact (harmonicAt_congr_nhds heq).1 hcomp.harmonicAt_re

#print axioms harmonicAt_comp_analyticAt

end Cantor.InverseSpectral.HomogeneousPW
