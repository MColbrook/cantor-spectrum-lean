module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.Linarith

/-!
# Bounds for an assumed trace formula

This file formalizes the inequalities used after the trace formula in
Proposition 4.1 of `cantor_spectrum_and_half_line.tex`. It does not construct a
Schrödinger operator or prove an inverse spectral theorem. The trace identity,
Dirichlet-divisor interval membership, and summability are explicit hypotheses.

The series comparison proofs reuse Mathlib's `Summable.of_norm_bounded` and
`tsum_of_norm_bounded` (Sébastien Gouëzel, Heather Macbeth, Johannes Hölzl,
Yury Kudryashov; Apache-2.0). The a.e.-to-everywhere step reuses
`MeasureTheory.Measure.eq_of_ae_eq` from Yury Kudryashov's Mathlib
open-positive-measure theory (Apache-2.0).
-/

public section

namespace Cantor

open MeasureTheory
open scoped BigOperators BoundedContinuousFunction

/-- A Dirichlet-divisor trace term is bounded by the corresponding gap length. -/
theorem trace_term_bound {a b mu : ℝ} (ha : a ≤ mu) (hb : mu ≤ b) :
    |a + b - 2 * mu| ≤ b - a := by
  apply abs_le.mpr
  constructor <;> linarith

/-- The finite trace sum is bounded by the sum of the gap lengths. -/
theorem trace_finite_sum_bound {ι : Type*} (s : Finset ι) (a b mu : ι → ℝ)
    (ha : ∀ i ∈ s, a i ≤ mu i) (hb : ∀ i ∈ s, mu i ≤ b i) :
    |∑ i ∈ s, (a i + b i - 2 * mu i)| ≤ ∑ i ∈ s, (b i - a i) := by
  calc
    |∑ i ∈ s, (a i + b i - 2 * mu i)| ≤
        ∑ i ∈ s, |a i + b i - 2 * mu i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (b i - a i) := Finset.sum_le_sum fun i hi =>
      trace_term_bound (ha i hi) (hb i hi)

/-- Summability of the total gap lengths gives summability of the trace terms. -/
theorem trace_summable {ι : Type*} (a b mu : ι → ℝ)
    (hg : Summable fun i => b i - a i)
    (ha : ∀ i, a i ≤ mu i) (hb : ∀ i, mu i ≤ b i) :
    Summable fun i => a i + b i - 2 * mu i := by
  apply hg.of_norm_bounded
  intro i
  simpa only [Real.norm_eq_abs] using trace_term_bound (ha i) (hb i)

/-- An infinite trace sum is bounded by the summable total gap length. -/
theorem trace_tsum_bound {ι : Type*} (a b mu : ι → ℝ)
    (hg : Summable fun i => b i - a i)
    (ha : ∀ i, a i ≤ mu i) (hb : ∀ i, mu i ≤ b i) :
    |∑' i, (a i + b i - 2 * mu i)| ≤ ∑' i, (b i - a i) := by
  simpa only [Real.norm_eq_abs] using
    (tsum_of_norm_bounded hg.hasSum (fun i => show
      ‖a i + b i - 2 * mu i‖ ≤ b i - a i by
        simpa only [Real.norm_eq_abs] using trace_term_bound (ha i) (hb i)))

/-- A continuous real function bounded almost everywhere is bounded everywhere.
Here the measure is Lebesgue measure on the real line. -/
theorem continuous_bound_of_ae {w : ℝ → ℝ} {c : ℝ} (hw : Continuous w)
    (hbound : ∀ᵐ x ∂volume, |w x| ≤ c) : ∀ x, |w x| ≤ c := by
  have heq : (fun x => min |w x| c) =ᵐ[volume] fun x => |w x| :=
    hbound.mono fun _ hx => min_eq_left hx
  have hall := MeasureTheory.Measure.eq_of_ae_eq heq (hw.abs.min continuous_const) hw.abs
  intro x
  exact min_eq_left_iff.mp (congrFun hall x)

/-- Given an a.e. trace identity, continuity upgrades the series estimate to a
pointwise bound. This theorem assumes rather than proves the trace identity. -/
theorem trace_continuous_bound {ι : Type*} (a b : ι → ℝ) (mu : ι → ℝ → ℝ)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hg : Summable fun i => b i - a i)
    (ha : ∀ i x, a i ≤ mu i x) (hb : ∀ i x, mu i x ≤ b i)
    (htrace : ∀ᵐ x ∂volume, w x = ∑' i, (a i + b i - 2 * mu i x)) :
    ∀ x, |w x| ≤ ∑' i, (b i - a i) := by
  apply continuous_bound_of_ae hw
  filter_upwards [htrace] with x hx
  rw [hx]
  exact trace_tsum_bound a b (fun i => mu i x) hg (fun i => ha i x) (fun i => hb i x)

/-- The uniform-norm estimate obtained from an assumed a.e. trace identity for
a bounded continuous real potential. No spectral conclusion is asserted. -/
theorem trace_uniform_norm_bound {ι : Type*} (a b : ι → ℝ) (mu : ι → ℝ → ℝ)
    (w : ℝ →ᵇ ℝ) (hg : Summable fun i => b i - a i)
    (ha : ∀ i x, a i ≤ mu i x) (hb : ∀ i x, mu i x ≤ b i)
    (htrace : ∀ᵐ x ∂volume, w x = ∑' i, (a i + b i - 2 * mu i x)) :
    ‖w‖ ≤ ∑' i, (b i - a i) := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  simpa only [Real.norm_eq_abs] using
    trace_continuous_bound a b mu w w.continuous hg ha hb htrace x

end Cantor

#print axioms Cantor.trace_term_bound
#print axioms Cantor.trace_finite_sum_bound
#print axioms Cantor.trace_summable
#print axioms Cantor.trace_tsum_bound
#print axioms Cantor.continuous_bound_of_ae
#print axioms Cantor.trace_continuous_bound
#print axioms Cantor.trace_uniform_norm_bound

