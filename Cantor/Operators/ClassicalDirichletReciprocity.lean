module

public import Cantor.Operators.ZeroBoundaryH1Limit
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Actual Dirichlet reciprocity for classical zero boundary solutions

Classical zero boundary values are converted to genuine H¹₀ membership by
the constructed strong approximation. Compact Green integration by parts
extends to every H¹₀ test by the actual closed-kernel/density theorem.
Symmetry is the symmetry of the real L² gradient pairing. No reciprocity,
trace or variational-solution hypothesis is supplied in the final theorem.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 2000000

namespace Cantor.Operators

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem inner_gradient_eq_neg_inner_laplacian {Ω : Opens E} {u : E→ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hf : MemLp (Δ u) 2 (volume.restrict (Ω : Set E)))
    (U : W1p volume Ω 2) (hU : W1p.value U=ᵐ[volume.restrict (Ω : Set E)] u)
    (V : W1p0 volume Ω 2) :
    ⟪W1p.gradient U,W1p.gradient (V : W1p volume Ω 2)⟫_ℝ=
      -⟪hf.toLp (Δ u),W1p.value (V : W1p volume Ω 2)⟫_ℝ := by
  have hUg := W1p.gradient_ae_eq_of_contDiffOn U (hu.of_le (by simp)) hU
  let f := hf.toLp (Δ u)
  let L : W1p volume Ω 2→L[ℝ]ℝ :=
    (innerSL ℝ (W1p.gradient U)).comp W1p.gradient+(innerSL ℝ f).comp W1p.value
  have htest : ∀φ : 𝓓(Ω,ℝ),W1p.ofTestFunctionₗ volume Ω 2 φ∈L.ker := by
    intro φ
    change ⟪W1p.gradient U,W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ+
      ⟪f,W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ=0
    have hgrad : ⟪W1p.gradient U,W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ=
        ∫x,⟪∇ u x,∇ (φ : E→ℝ) x⟫_ℝ := by
      rw [L2.inner_def]
      calc
        _ = ∫x in Ω,⟪∇ u x,∇ (φ : E→ℝ) x⟫_ℝ := by
          apply integral_congr_ae
          filter_upwards [hUg,gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hxU hxφ
          rw [hxU,W1p.gradient_ofTestFunctionₗ,hxφ]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx=>by rw [gradient_of_notMem_tsupport (fun h=>hx (φ.tsupport_subset h))];simp)
    have hforce : ⟪f,W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ=∫x,φ x*Δ u x := by
      rw [L2.inner_def]
      calc
        _ = ∫x in Ω,φ x*Δ u x := by
          apply integral_congr_ae
          filter_upwards [hf.coeFn_toLp,W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ]
            with x hxF hxφ
          rw [hxφ]
          dsimp only [f]
          rw [hxF]
          simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx=>by simp only [φ.zero_on_compl hx,Pi.zero_apply,zero_mul])
    rw [hgrad,hforce,integral_inner_gradient_eq_neg_integral_mul_laplacian
      (fun x hx=>(hu.contDiffAt (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))).of_le (by simp))
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]
    ring
  have hker := w1p0Submodule_subset_of_isClosed L.isClosed_ker htest V.property
  change ⟪W1p.gradient U,W1p.gradient (V : W1p volume Ω 2)⟫_ℝ+
    ⟪f,W1p.value (V : W1p volume Ω 2)⟫_ℝ=0 at hker
  exact eq_neg_of_add_eq_zero_left hker

/-- Genuine reciprocity for actual classical Dirichlet solutions. This is
proved on every bounded open finite-dimensional Euclidean domain, including
slit domains, without a smoothness assumption on the boundary. -/
theorem setIntegral_mul_laplacian_comm_of_classical_zero_boundary
    {Ω : Opens E} (hb : IsBounded (Ω : Set E)) {u v : E→ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hcU : ContinuousOn u (closure (Ω : Set E)))
    (hzeroU : ∀x∈frontier (Ω : Set E),u x=0)
    (hv : ContDiffOn ℝ ∞ v Ω) (hcV : ContinuousOn v (closure (Ω : Set E)))
    (hzeroV : ∀x∈frontier (Ω : Set E),v x=0)
    (hf : MemLp (Δ u) 2 (volume.restrict (Ω : Set E)))
    (hg : MemLp (Δ v) 2 (volume.restrict (Ω : Set E))) :
    (∫x in Ω,u x*Δ v x)=(∫x in Ω,v x*Δ u x) := by
  letI : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨U,hU⟩ := exists_W1p0_of_classical_zero_boundary hb hu hcU hzeroU (hf.integrable (by norm_num))
  obtain ⟨V,hV⟩ := exists_W1p0_of_classical_zero_boundary hb hv hcV hzeroV (hg.integrable (by norm_num))
  have huv := inner_gradient_eq_neg_inner_laplacian hu hf (U : W1p volume Ω 2) hU V
  have hvu := inner_gradient_eq_neg_inner_laplacian hv hg (V : W1p volume Ω 2) hV U
  have hpair : ⟪hf.toLp (Δ u),W1p.value (V : W1p volume Ω 2)⟫_ℝ=
      ⟪hg.toLp (Δ v),W1p.value (U : W1p volume Ω 2)⟫_ℝ := by
    have hsym := real_inner_comm (W1p.gradient (U : W1p volume Ω 2))
      (W1p.gradient (V : W1p volume Ω 2))
    linarith
  calc
    _ = ⟪hg.toLp (Δ v),W1p.value (U : W1p volume Ω 2)⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp,hU] with x hxg hxU
      simp [hxg,hxU,RCLike.inner_apply,mul_comm]
    _ = ⟪hf.toLp (Δ u),W1p.value (V : W1p volume Ω 2)⟫_ℝ := hpair.symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp,hV] with x hxf hxV
      simp [hxf,hxV,RCLike.inner_apply,mul_comm]

#print axioms inner_gradient_eq_neg_inner_laplacian
#print axioms setIntegral_mul_laplacian_comm_of_classical_zero_boundary

end Cantor.Operators
