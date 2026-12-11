module

public import Cantor.InverseSpectral.InfiniteAbel.CompactCauchy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Genuine uniqueness and simplicity of Cauchy zeros in charge-free gaps

The support-aware canonical derivative is a strictly positive integral
of squared real inverse distances. Its real restriction is strictly
increasing on every genuine charge-free interval. A zero there is
therefore unique and has nonzero complex derivative.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.InverseSpectral.Comb
open scoped Topology

theorem strictMonoOn_real_resolventTransform_of_gap {mu : Measure ℝ} [IsFiniteMeasure mu]
    (hmu : mu≠0) {a b : ℝ} (hnull : mu (Ioo a b)=0) :
    StrictMonoOn (fun x : ℝ=>(resolventTransform mu (x : ℂ)).re) (Ioo a b) := by
  have hDeriv (x : ℝ) (hx : x∈Ioo a b) := hasDerivAt_resolventTransform (μ:=mu) (x : ℂ)
    (complex_not_mem_image_support (not_mem_support_of_null_gap hnull hx))
  apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
  · intro x hx
    exact (hDeriv x hx).real_of_complex.continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x∈Ioo a b := interior_subset hx
    have hpos := real_deriv_resolventTransform_pos_of_gap hmu hnull hx'
    rw [(hDeriv x hx').deriv] at hpos
    rw [(hDeriv x hx').real_of_complex.deriv]
    exact hpos

theorem eq_of_resolventTransform_zero_in_gap {mu : Measure ℝ} [IsFiniteMeasure mu]
    (hmu : mu≠0) {a b x y : ℝ} (hnull : mu (Ioo a b)=0)
    (hx : x∈Ioo a b) (hy : y∈Ioo a b)
    (hxzero : resolventTransform mu (x : ℂ)=0) (hyzero : resolventTransform mu (y : ℂ)=0) : x=y := by
  apply (strictMonoOn_real_resolventTransform_of_gap hmu hnull).injOn hx hy
  change (resolventTransform mu (x : ℂ)).re=(resolventTransform mu (y : ℂ)).re
  rw [hxzero,hyzero]

theorem deriv_resolventTransform_ne_zero_in_gap {mu : Measure ℝ} [IsFiniteMeasure mu]
    (hmu : mu≠0) {a b x : ℝ} (hnull : mu (Ioo a b)=0) (hx : x∈Ioo a b) :
    deriv (resolventTransform mu) (x : ℂ)≠0 := by
  have hpos := real_deriv_resolventTransform_pos_of_gap hmu hnull hx
  intro heq
  rw [heq,zero_re] at hpos
  exact (lt_irrefl _ hpos)

#print axioms strictMonoOn_real_resolventTransform_of_gap
#print axioms eq_of_resolventTransform_zero_in_gap
#print axioms deriv_resolventTransform_ne_zero_in_gap

end Cantor.InverseSpectral.InfiniteAbel
