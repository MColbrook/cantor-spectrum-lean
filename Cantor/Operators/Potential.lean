module

public import Cantor.Operators.Domain
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Actual bounded real potential multiplication on complex L²

This is pointwise multiplication by a bounded continuous real function on
configuration space. The operator norm bound and symmetry are proved from
the actual almost-everywhere action. It is not an abstract placeholder for a
potential. The resulting Schrödinger partial operator has exactly the H²
domain and the distributional action −Δf + Vf.

Reuse: Mathlib's Holder bilinear construction (Jireh Loreaux), L² inner-product
integral (Mathlib contributors), and bounded continuous functions; Apache-2.0.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory TemperedDistribution
open scoped BoundedContinuousFunction SchwartzMap Laplacian Topology ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem potential_memLp (V : E →ᵇ ℝ) :
    MemLp (fun x => (V x : ℂ)) ∞ (volume : Measure E) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp V.continuous).aestronglyMeasurable) ‖V‖
  exact Filter.Eventually.of_forall fun x => by
    change ‖(V x : ℂ)‖ ≤ ‖V‖
    rw [Complex.norm_real]
    exact V.norm_coe_le_norm x

/-- The actual real potential, complexified and represented in L∞. -/
def potentialLinf (V : E →ᵇ ℝ) : Lp ℂ ∞ (volume : Measure E) :=
  (potential_memLp V).toLp (fun x => (V x : ℂ))

theorem potentialLinf_ae (V : E →ᵇ ℝ) :
    potentialLinf V =ᵐ[volume] fun x => (V x : ℂ) :=
  (potential_memLp V).coeFn_toLp

/-- Bounded multiplication by V on the genuine complex Hilbert space L²(E). -/
def potentialOp (V : E →ᵇ ℝ) : L2Space E →L[ℂ] L2Space E :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (potentialLinf V)

theorem potentialOp_ae (V : E →ᵇ ℝ) (f : L2Space E) :
    potentialOp V f =ᵐ[volume] fun x => (V x : ℂ) * f x := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (potentialLinf V) f
  filter_upwards [h, potentialLinf_ae V] with x hx hV
  simpa [potentialOp, hV] using hx

theorem potentialOp_eq_smul (V : E →ᵇ ℝ) (f : L2Space E) :
    potentialOp V f = (potentialLinf V • f : L2Space E) := by
  apply Lp.ext
  filter_upwards [potentialOp_ae V f, Lp.coeFn_lpSMul (r := 2) (potentialLinf V) f,
    potentialLinf_ae V] with x h1 h2 h3
  simp only [h1, h2, smul_eq_mul, Pi.mul_apply, h3]

/-- For a smooth potential of temperate growth, the genuine L² multiplication
operator agrees with multiplication of tempered distributions. -/
theorem potentialOp_toDistribution (V : E →ᵇ ℝ)
    (hV : (fun x => (V x : ℂ)).HasTemperateGrowth) (f : L2Space E) :
    toDistribution E (potentialOp V f) =
      smulLeftCLM ℂ (fun x => (V x : ℂ)) (toDistribution E f) := by
  rw [potentialOp_eq_smul]
  exact Lp.toTemperedDistribution_smul_eq hV (potential_memLp V) f

theorem potentialOp_apply_norm_le (V : E →ᵇ ℝ) (f : L2Space E) :
    ‖potentialOp V f‖ ≤ ‖V‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [potentialOp_ae V f] with x hx
  rw [hx, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm x) (norm_nonneg _)

theorem potentialOp_norm_le (V : E →ᵇ ℝ) : ‖potentialOp V‖ ≤ ‖V‖ :=
  ContinuousLinearMap.opNorm_le_bound (potentialOp V) (norm_nonneg V)
    (potentialOp_apply_norm_le V)

/-- Real multiplication is symmetric with respect to the actual L² inner
product, not merely a formal expression on pointwise functions. -/
theorem potentialOp_symmetric (V : E →ᵇ ℝ) (f g : L2Space E) :
    ⟪potentialOp V f, g⟫_ℂ = ⟪f, potentialOp V g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialOp_ae V f, potentialOp_ae V g] with x hf hg
  rw [hf, hg]
  simp [RCLike.inner_apply, mul_comm, mul_assoc]

/-- The actual continuum Schrödinger partial operator −Δ+V in L²(E). -/
def schrodinger (V : E →ᵇ ℝ) : L2Space E →ₗ.[ℂ] L2Space E where
  domain := h2Domain E
  toFun := negativeLaplacianLinearMap E +
    (potentialOp V).toLinearMap.comp (h2Domain E).subtype

@[simp] theorem schrodinger_domain (V : E →ᵇ ℝ) :
    (schrodinger V).domain = h2Domain E := rfl

theorem schrodinger_action (V : E →ᵇ ℝ) (f : (schrodinger V).domain) :
    schrodinger V f = freeLaplacian E f + potentialOp V f.1 := rfl

theorem schrodinger_distribution_action (V : E →ᵇ ℝ) (f : (schrodinger V).domain) :
    toDistribution E (schrodinger V f) =
      -Δ (toDistribution E f.1) + toDistribution E (potentialOp V f.1) := by
  change toDistribution E
    (negativeLaplacian E (⟨f.1, f.2⟩ : h2Domain E) + potentialOp V f.1) = _
  rw [map_add]
  exact congrArg (fun z => z + toDistribution E (potentialOp V f.1))
    (negativeLaplacian_toDistribution E (⟨f.1, f.2⟩ : h2Domain E))

theorem schrodinger_dense (V : E →ᵇ ℝ) :
    Dense ((schrodinger V).domain : Set (L2Space E)) := h2Domain_dense E

end Cantor.Operators

#print axioms Cantor.Operators.potentialOp_norm_le
#print axioms Cantor.Operators.potentialOp_symmetric
#print axioms Cantor.Operators.schrodinger_distribution_action
