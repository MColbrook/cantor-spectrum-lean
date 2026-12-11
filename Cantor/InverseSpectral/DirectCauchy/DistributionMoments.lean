module

public import Cantor.InverseSpectral.DirectCauchy.ExtendedLayercake
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Actual moment comparison from all strict-superlevel bounds

The strict extended layer-cake identity converts a distributional measure
inequality into every positive real-power moment inequality. Infinite
values are permitted throughout. This will give the full range of
exponents in the harmonic maximal transfer, without a prior finiteness
or integrability assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem root_threshold_iff {a b : ℝ≥0∞} {p : ℝ} (hp : 0<p) :
    a<b^p ↔a^(p⁻¹)<b := by
  have h := ENNReal.rpow_lt_rpow_iff (x:=a) (y:=b^p) (inv_pos.mpr hp)
  rw [←ENNReal.rpow_mul,mul_inv_cancel₀ hp.ne',ENNReal.rpow_one] at h
  exact h.symm

theorem moment_comparison_of_distribution {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (mu : Measure α) (nu : Measure β) [SFinite mu] [SFinite nu]
    {f : α→ℝ≥0∞} {g : β→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ≥0∞} (hA : A≠∞) (hB : B≠∞)
    (hdistribution : ∀lambda : ℝ≥0∞,
      A*mu {x|lambda<f x}≤B*nu {y|lambda<g y}) {p : ℝ} (hp : 0<p) :
    A*(∫⁻x,(f x)^p ∂mu)≤B*(∫⁻y,(g y)^p ∂nu) := by
  have hfp : Measurable (fun x => (f x)^p) := by fun_prop
  have hgp : Measurable (fun y => (g y)^p) := by fun_prop
  rw [lintegral_eq_strict_extended_layercake mu hfp,
    lintegral_eq_strict_extended_layercake nu hgp,
    ←lintegral_const_mul' _ _ hA,←lintegral_const_mul' _ _ hB]
  apply lintegral_mono
  intro t
  dsimp only
  have heqf : {x|ENNReal.ofReal t<(f x)^p}={x|(ENNReal.ofReal t)^(p⁻¹)<f x} := by
    ext x;exact root_threshold_iff hp
  have heqg : {y|ENNReal.ofReal t<(g y)^p}={y|(ENNReal.ofReal t)^(p⁻¹)<g y} := by
    ext y;exact root_threshold_iff hp
  rw [heqf,heqg]
  exact hdistribution _

#print axioms root_threshold_iff
#print axioms moment_comparison_of_distribution

end Cantor.InverseSpectral.DirectCauchy
