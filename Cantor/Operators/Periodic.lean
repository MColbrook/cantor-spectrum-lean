module

public import Cantor.Operators.CompactPerturbation
public import TauCeti.Analysis.Sobolev.Circle.Green
public import TauCeti.Analysis.Sobolev.Circle.Multiplier

/-!
# Genuine periodic Schrödinger operators on the circle

The ambient Fourier-coefficient H⁰ space is canonically linearly isometric to
actual complex L²(AddCircle T) with normalized Haar measure. The domain is
the inclusion of actual periodic H². The kinetic operator is the canonical
circle realization of −∂², and the potential acts by genuine pointwise
multiplication under the L² isometry. No finite matrix truncation is used.

Reuse: Tau Ceti contributors, canonical commit
2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0, Apache-2.0, especially
Analysis/Sobolev/Circle/Green.lean, Lp.lean and Multiplier.lean.
This module targets the coordinated canonical Lean 4.37.0-rc1 environment.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory TauCeti
open scoped InnerProductSpace ENNReal

variable {T : ℝ} [Fact (0 < T)]

/-- Actual complex L² on the periodic circle, written in its unitary Fourier
coefficient representation. -/
abbrev PeriodicL2 := CircleSobolev 0 ℂ

theorem periodicPotential_memLp (V : C(AddCircle T, ℝ)) :
    MemLp (fun x => (V x : ℂ)) ∞ (AddCircle.haarAddCircle (T := T)) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp V.continuous).aestronglyMeasurable) ‖V‖
  exact Filter.Eventually.of_forall fun x => by
    change ‖(V x : ℂ)‖ ≤ ‖V‖
    rw [Complex.norm_real]
    exact V.norm_coe_le_norm x

/-- A bounded continuous real periodic potential as an actual L∞ class. -/
def periodicPotentialLinf (V : C(AddCircle T, ℝ)) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := T)) :=
  (periodicPotential_memLp V).toLp (fun x => (V x : ℂ))

theorem periodicPotentialLinf_ae (V : C(AddCircle T, ℝ)) :
    periodicPotentialLinf V =ᵐ[AddCircle.haarAddCircle] fun x => (V x : ℂ) :=
  (periodicPotential_memLp V).coeFn_toLp

/-- Actual bounded real multiplication on periodic L². -/
def periodicPotentialOp (V : C(AddCircle T, ℝ)) : PeriodicL2 →L[ℂ] PeriodicL2 :=
  CircleSobolev.multiplicationOperator (periodicPotentialLinf V)

theorem periodicPotentialOp_ae (V : C(AddCircle T, ℝ)) (f : PeriodicL2) :
    CircleSobolev.toLpₗᵢ T (periodicPotentialOp V f) =ᵐ[AddCircle.haarAddCircle]
      fun x => (V x : ℂ) * CircleSobolev.toLpₗᵢ T f x := by
  have h := CircleSobolev.toLpₗᵢ_multiplicationOperator_ae (periodicPotentialLinf V) f
  filter_upwards [h, periodicPotentialLinf_ae V] with x hx hV
  simpa only [periodicPotentialOp, hV] using hx

theorem periodicPotentialOp_apply_norm_le (V : C(AddCircle T, ℝ)) (f : PeriodicL2) :
    ‖periodicPotentialOp V f‖ ≤ ‖V‖ * ‖f‖ := by
  have h : ‖CircleSobolev.toLpₗᵢ T (periodicPotentialOp V f)‖ ≤
      ‖V‖ * ‖CircleSobolev.toLpₗᵢ T f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [periodicPotentialOp_ae V f] with x hx
    rw [hx, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm x) (norm_nonneg _)
  simpa only [LinearIsometryEquiv.norm_map] using h

theorem periodicPotentialOp_norm_le (V : C(AddCircle T, ℝ)) :
    ‖periodicPotentialOp V‖ ≤ ‖V‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V)
    (periodicPotentialOp_apply_norm_le V)

theorem periodicPotentialOp_symmetric (V : C(AddCircle T, ℝ)) (f g : PeriodicL2) :
    ⟪periodicPotentialOp V f, g⟫_ℂ = ⟪f, periodicPotentialOp V g⟫_ℂ := by
  have h : ⟪CircleSobolev.toLpₗᵢ T (periodicPotentialOp V f),
      CircleSobolev.toLpₗᵢ T g⟫_ℂ =
      ⟪CircleSobolev.toLpₗᵢ T f, CircleSobolev.toLpₗᵢ T (periodicPotentialOp V g)⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [periodicPotentialOp_ae V f, periodicPotentialOp_ae V g] with x hf hg
    rw [hf, hg]
    simp [RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]
  simpa only [LinearIsometryEquiv.inner_map_map] using h

/-- The actual periodic −∂²+V on periodic H² in actual periodic L². -/
def periodicSchrodinger (T : ℝ) [Fact (0 < T)] (V : C(AddCircle T, ℝ)) :
    PeriodicL2 →ₗ.[ℂ] PeriodicL2 :=
  (periodicPotentialOp V).toLinearMap +ᵥ CircleSobolev.laplacianRealization ℂ T

theorem periodicSchrodinger_domain (V : C(AddCircle T, ℝ)) :
    (periodicSchrodinger T V).domain =
      (CircleSobolev.laplacianRealization ℂ T).domain := rfl

theorem mem_periodicSchrodinger_domain_iff (V : C(AddCircle T, ℝ)) (f : PeriodicL2) :
    f ∈ (periodicSchrodinger T V).domain ↔
      ∃ a : CircleSobolev 2 ℂ, CircleSobolev.inclusion zero_le_two a = f :=
  CircleSobolev.mem_domain_laplacianRealization_iff

theorem periodicSchrodinger_action (V : C(AddCircle T, ℝ))
    (f : (periodicSchrodinger T V).domain) :
    periodicSchrodinger T V f = periodicPotentialOp V f.1 +
      CircleSobolev.laplacianRealization ℂ T f := rfl

/-- Every continuous real potential gives a self-adjoint genuine periodic
Schrödinger operator on exactly periodic H². -/
theorem periodicSchrodinger_isSelfAdjoint (V : C(AddCircle T, ℝ)) :
    IsSelfAdjoint (periodicSchrodinger T V) :=
  isSelfAdjoint_bounded_perturbation
    (CircleSobolev.isSelfAdjoint_laplacianRealization (Fact.out : 0 < T).ne')
    (periodicPotentialOp_symmetric V)

theorem periodicSchrodinger_isClosed (V : C(AddCircle T, ℝ)) :
    (periodicSchrodinger T V).IsClosed :=
  (periodicSchrodinger_isSelfAdjoint V).isClosed

/-- The actual periodic Schrödinger operator has compact resolvent for every
continuous real potential, with no smallness assumption. -/
theorem periodicSchrodinger_hasCompactResolvent (V : C(AddCircle T, ℝ)) :
    (periodicSchrodinger T V).HasCompactResolvent :=
  hasCompactResolvent_bounded_perturbation
    (CircleSobolev.isSelfAdjoint_laplacianRealization (Fact.out : 0 < T).ne')
    (CircleSobolev.hasCompactResolvent_laplacianRealization (Fact.out : 0 < T).ne')
    (periodicPotentialOp_symmetric V)

end Cantor.Operators

#print axioms Cantor.Operators.periodicPotentialOp_norm_le
#print axioms Cantor.Operators.periodicPotentialOp_ae
#print axioms Cantor.Operators.periodicSchrodinger_isSelfAdjoint
#print axioms Cantor.Operators.periodicSchrodinger_hasCompactResolvent
