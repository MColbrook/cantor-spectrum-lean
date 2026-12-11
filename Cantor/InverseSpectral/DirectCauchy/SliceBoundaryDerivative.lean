module

public import Cantor.InverseSpectral.InfiniteAbel.GreenDifferential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import TauCeti.Analysis.Calculus.Deriv.CountableLevels

/-! # The actual derivative of a boundary value from convergent slice integrals

The classical fundamental theorem on each genuine horizontal slice,
followed by its actual boundary limit, identifies an actual indefinite
integral on the real axis. Canonical Lebesgue differentiation gives its
almost-everywhere derivative. That derivative is zero on a zero carrier
by the canonical countable-level theorem. No reflectionless boundary
gradient or Sobolev trace is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem boundary_hasDerivAt_of_slice_integrals
    {u du : ℝ→ℝ→ℝ} {g d : ℝ→ℝ}
    (htrace : ∀x,Tendsto (fun eta : ℝ => u eta x) (𝓝[>] 0) (𝓝 (g x)))
    (hderiv : ∀eta : ℝ,0<eta → ∀x,HasDerivAt (u eta) (du eta x) x)
    (hcont : ∀eta : ℝ,0<eta → Continuous (du eta))
    (hd : LocallyIntegrable d volume)
    (hconv : ∀a b : ℝ,Tendsto (fun eta : ℝ => ∫x in a..b,du eta x) (𝓝[>] 0)
      (𝓝 (∫x in a..b,d x))) :
    ∀ᵐx : ℝ,HasDerivAt g (d x) x := by
  have hinterval (a b : ℝ) : (∫x in a..b,d x)=g b-g a := by
    have heq : (fun eta : ℝ => ∫x in a..b,du eta x)=ᶠ[𝓝[>] 0]
        (fun eta : ℝ => u eta b-u eta a) := by
      filter_upwards [self_mem_nhdsWithin] with eta heta
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hderiv eta heta x) ((hcont eta heta).intervalIntegrable a b)
    exact tendsto_nhds_unique ((hconv a b).congr' heq) ((htrace b).sub (htrace a))
  have hrep : g=(fun x : ℝ => g 0+∫t in (0:ℝ)..x,d t) := by
    funext x
    have h := hinterval 0 x
    linarith
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hd] with x hx
  have ht := (hx 0).const_add (g 0)
  simpa only [←hrep] using! ht

theorem boundary_slice_derivative_zero_on_carrier {K : Set ℝ} (hK : MeasurableSet K)
    {u du : ℝ→ℝ→ℝ} {g d : ℝ→ℝ}
    (htrace : ∀x,Tendsto (fun eta : ℝ => u eta x) (𝓝[>] 0) (𝓝 (g x)))
    (hderiv : ∀eta : ℝ,0<eta → ∀x,HasDerivAt (u eta) (du eta x) x)
    (hcont : ∀eta : ℝ,0<eta → Continuous (du eta))
    (hd : LocallyIntegrable d volume)
    (hconv : ∀a b : ℝ,Tendsto (fun eta : ℝ => ∫x in a..b,du eta x) (𝓝[>] 0)
      (𝓝 (∫x in a..b,d x))) (hzero : ∀x∈K,g x=0) :
    ∀ᵐ(x : ℝ) ∂volume.restrict K,d x=0 := by
  have hD := boundary_hasDerivAt_of_slice_integrals htrace hderiv hcont hd hconv
  have hlevel := (countable_singleton (0:ℝ)).ae_deriv_eq_zero_on_preimage g volume
  filter_upwards [ae_restrict_of_ae hD,ae_restrict_of_ae hlevel,ae_restrict_mem hK] with x hx hxl hxK
  have h0 := hxl (show g x∈({0}:Set ℝ) by simp only [mem_singleton_iff,hzero x hxK])
  simpa only [hx.deriv] using! h0

#print axioms boundary_hasDerivAt_of_slice_integrals
#print axioms boundary_slice_derivative_zero_on_carrier

end Cantor.InverseSpectral.DirectCauchy
