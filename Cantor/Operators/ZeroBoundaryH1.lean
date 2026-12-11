module

public import Cantor.Operators.ZeroBoundaryApproximation
public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual H¹₀ approximation for smooth classical zero boundary values -/

@[expose] public noncomputable section

namespace Cantor.Operators

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem norm_sq_ofTestFunction_eq_integrals {Ω : Opens E} (w : 𝓓(Ω,ℝ)) :
    ‖W1p.ofTestFunctionₗ volume Ω 2 w‖^2=(∫x,(w x)^2)+(∫x,‖∇ (w : E→ℝ) x‖^2) := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← W1p.integral_value_sq_eq_norm_value_sq,← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  congr 1
  · calc
      _ = ∫x in Ω,(w x)^2 := integral_congr_ae
        ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) w).mono (fun x hx=>by rw [hx]))
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx=>by simp only [w.zero_on_compl hx,Pi.zero_apply,zero_pow (by decide : 2≠0)])
  · calc
      _ = ∫x in Ω,‖∇ (w : E→ℝ) x‖^2 := by
        apply integral_congr_ae
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 w] with x hx
        rw [W1p.gradient_ofTestFunctionₗ,hx]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx=>by rw [gradient_of_notMem_tsupport (fun h=>hx (w.tsupport_subset h))];simp)

noncomputable def zeroBoundarySobolev (Ω : Opens E) (hb : IsBounded (Ω : Set E))
    (u : E→ℝ) (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    W1p0 volume Ω 2 :=
  ⟨W1p.ofTestFunctionₗ volume Ω 2 (zeroBoundaryTest Ω hb u hu hc hzero epsilon hepsilon),
    W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩

theorem norm_sq_zeroBoundarySobolev_sub_le {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) (hf : IntegrableOn (Δ u) (Ω : Set E))
    {epsilon delta : ℝ} (hepsilon : 0<epsilon) (hle : epsilon≤delta) :
    ‖zeroBoundarySobolev Ω hb u hu hc hzero epsilon hepsilon-
      zeroBoundarySobolev Ω hb u hu hc hzero delta (hepsilon.trans_le hle)‖^2
      ≤(4*delta)^2*volume.real (Ω : Set E)+4*delta*(∫x in Ω,|Δ u x|) := by
  have hdelta : 0<delta := hepsilon.trans_le hle
  change ‖W1p.ofTestFunctionₗ volume Ω 2 (zeroBoundaryTest Ω hb u hu hc hzero epsilon hepsilon)-
    W1p.ofTestFunctionₗ volume Ω 2 (zeroBoundaryTest Ω hb u hu hc hzero delta hdelta)‖^2≤_
  rw [← map_sub,norm_sq_ofTestFunction_eq_integrals]
  exact add_le_add (integral_sq_test_le hb _ (by positivity)
    (zeroBoundaryTest_sub_bound hb hu hc hzero hepsilon hle))
    (integral_sq_gradient_zeroBoundaryTest_sub_le hb hu hc hzero hf hepsilon hle)

#print axioms norm_sq_ofTestFunction_eq_integrals
#print axioms norm_sq_zeroBoundarySobolev_sub_le

end Cantor.Operators
