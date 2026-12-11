module

public import Cantor.InverseSpectral.DirectCauchy.CompactHarmonicMeasureComparison
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Actual L1 approximation and dominated boundary evaluation

The first estimate is the literal integral error under a dominated
measure. The second constructs continuous boundary approximations to
every actual integrable datum, using Mathlib's proved regular-measure
density theorem. These are analytical estimates, with no supplied
harmonicity, boundary convergence, or Hardy conclusion.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

theorem integral_error_le_of_measure_le_smul {X : Type*} [MeasurableSpace X]
    {mu nu : Measure X} {C : ℝ} (hC : 0≤C) (hdom : mu≤ENNReal.ofReal C•nu)
    {f g : X→ℝ} (hf : Integrable f nu) (hg : Integrable g nu) :
    |(∫x,f x∂mu)-(∫x,g x∂mu)|≤C*(∫x,‖f x-g x‖∂nu) := by
  have hfm : Integrable f mu := hf.of_measure_le_smul ENNReal.ofReal_ne_top hdom
  have hgm : Integrable g mu := hg.of_measure_le_smul ENNReal.ofReal_ne_top hdom
  rw [←integral_sub hfm hgm]
  calc
    |∫x,f x-g x∂mu|≤∫x,‖f x-g x‖∂mu := by
      simpa only [Real.norm_eq_abs] using! norm_integral_le_integral_norm (fun x => f x-g x)
    _≤∫x,‖f x-g x‖∂(ENNReal.ofReal C•nu) :=
      integral_mono_measure hdom (Eventually.of_forall (fun x => norm_nonneg _))
        ((hf.sub hg).norm.smul_measure ENNReal.ofReal_ne_top)
    _=C*(∫x,‖f x-g x‖∂nu) := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul]

theorem exists_continuous_L1_approximation {X : Type*} [TopologicalSpace X] [NormalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {nu : Measure X} [nu.Regular] {g : X→ℝ} (hg : Integrable g nu) :
    ∃f : ℕ→C(X,ℝ),(∀n,Integrable (f n) nu) ∧
      Tendsto (fun n => ∫x,‖g x-f n x‖∂nu) atTop (𝓝 0) := by
  have happ (n : ℕ) : ∃f : X→ᵇℝ,
      (∫x,‖g x-f x‖∂nu)≤(1/2:ℝ)^n ∧ Integrable f nu :=
    hg.exists_boundedContinuous_integral_sub_le (pow_pos (by norm_num) n)
  choose f hbound hfi using happ
  refine ⟨fun n => (f n).toContinuousMap,hfi,?_⟩
  apply squeeze_zero (fun n => integral_nonneg (fun x => norm_nonneg _)) hbound
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

#print axioms integral_error_le_of_measure_le_smul
#print axioms exists_continuous_L1_approximation

end Cantor.InverseSpectral.DirectCauchy
