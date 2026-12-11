module

public import Cantor.InverseSpectral.Comb.VaryingFinite.DomainStability
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.Convex

/-! # Moving omitted values remain omitted in a nonconstant conformal limit

The slit points move with the actual finite comb coordinates. Subtracting
these convergent omitted values and applying the proved Hurwitz theorem
keeps every limiting slit point out of the nonconstant holomorphic image.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric TauCeti UpperHalfPlane
open scoped Topology

theorem locallyUniform_sub_moving_constant {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    {c : ℕ → ℂ} {v : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : TendstoLocallyUniformlyOn f F atTop U)
    (hc : Tendsto c atTop (𝓝 v)) :
    TendstoLocallyUniformlyOn (fun n z => f n z-c n) (fun z => F z-v) atTop U := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  have hfk := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hf.mono hKU)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  have he : 0 < epsilon/2 := half_pos hepsilon
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hfk) (epsilon/2) he,
    (Metric.tendsto_nhds.mp hc) (epsilon/2) he] with n hn hcn z hz
  have hcn' : dist v (c n) < epsilon/2 := by rwa [dist_comm]
  exact (dist_sub_sub_le _ _ _ _).trans_lt (by linarith [hn z hz])

theorem avoids_limit_of_moving_omitted_values {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    {c : ℕ → ℂ} {v : ℂ}
    (hfd : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (hc : Tendsto c atTop (𝓝 v))
    (homit : ∀ n, ∀ z ∈ upperHalfPlaneSet, f n z ≠ c n)
    (hnc : ¬ ∀ z ∈ upperHalfPlaneSet, F z = v) :
    ∀ z ∈ upperHalfPlaneSet, F z ≠ v := by
  have hconv := locallyUniform_sub_moving_constant isOpen_upperHalfPlaneSet hf hc
  have hnonzero : ¬ ∀ z ∈ upperHalfPlaneSet, F z-v = 0 := by
    intro h
    exact hnc (fun z hz => sub_eq_zero.mp (h z hz))
  have h := hurwitz_forall_ne isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected
    (Eventually.of_forall (fun n => (hfd n).sub_const (c n))) hconv
    (Eventually.of_forall (fun n z hz => sub_ne_zero.mpr (homit n z hz))).frequently hnonzero
  intro z hz heq
  exact h z hz (sub_eq_zero.mpr heq)

#print axioms locallyUniform_sub_moving_constant
#print axioms avoids_limit_of_moving_omitted_values

end Cantor.InverseSpectral.Comb
