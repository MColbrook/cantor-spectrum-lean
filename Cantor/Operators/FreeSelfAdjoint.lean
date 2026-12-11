module

public import Cantor.Operators.Potential
public import Cantor.Operators.SelfAdjointCriterion

/-!
# The Bessel resolvent and the continuum free Laplacian

The construction below uses the actual unitary L² Fourier transform and the
bounded real multiplier (1+|ξ|²)^(-1). It is the inverse Bessel potential of
order two. Its range is exactly the genuine H² domain. This supplies a direct
route to self-adjointness of the distributional negative Laplacian on that
domain, without invoking an unproved operator or inverse-spectral assumption.

Mathlib reuse: Moritz Doll's Fourier/Sobolev and tempered-distribution APIs;
the bounded potential multiplication in this project. Apache-2.0.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory TemperedDistribution FourierTransform
open scoped BoundedContinuousFunction SchwartzMap Laplacian Topology ENNReal InnerProductSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bounded real inverse Bessel symbol. -/
def inverseBesselSymbol : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ))
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).1.continuous 1
    (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (sq_nonneg ‖x‖)) (by norm_num))

@[simp] theorem inverseBesselSymbol_apply (x : E) :
    inverseBesselSymbol E x = (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := rfl

theorem inverseBesselSymbol_growth :
    (fun x => (inverseBesselSymbol E x : ℂ)).HasTemperateGrowth := by
  change (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (-1 : ℝ))).HasTemperateGrowth
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The bounded inverse Bessel operator on complex L². -/
def inverseBessel : L2Space E →L[ℂ] L2Space E :=
  fourierInvCLM ℂ (L2Space E) ∘L potentialOp (inverseBesselSymbol E) ∘L
    fourierCLM ℂ (L2Space E)

theorem inverseBessel_apply (f : L2Space E) :
    inverseBessel E f = 𝓕⁻ (potentialOp (inverseBesselSymbol E) (𝓕 f)) := rfl

theorem inverseBessel_toDistribution (f : L2Space E) :
    toDistribution E (inverseBessel E f) =
      besselPotential E ℂ (-2) (toDistribution E f) := by
  change Lp.toTemperedDistribution (𝓕⁻ (potentialOp (inverseBesselSymbol E) (𝓕 f))) = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  change 𝓕⁻ (toDistribution E (potentialOp (inverseBesselSymbol E) (𝓕 f))) = _
  rw [potentialOp_toDistribution _ (inverseBesselSymbol_growth E)]
  change 𝓕⁻ (smulLeftCLM ℂ (fun x => (inverseBesselSymbol E x : ℂ))
      (Lp.toTemperedDistribution (𝓕 f))) = _
  rw [← Lp.fourier_toTemperedDistribution_eq]
  simp only [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply,
    inverseBesselSymbol_apply]
  norm_num [toDistribution]

theorem inverseBessel_symmetric (f g : L2Space E) :
    ⟪inverseBessel E f, g⟫_ℂ = ⟪f, inverseBessel E g⟫_ℂ := by
  rw [← Lp.inner_fourier_eq (inverseBessel E f) g,
    ← Lp.inner_fourier_eq f (inverseBessel E g)]
  simp only [inverseBessel_apply, fourier_fourierInv_eq]
  exact potentialOp_symmetric (inverseBesselSymbol E) (𝓕 f) (𝓕 g)

/-- The inverse Bessel operator gains two Sobolev derivatives. -/
theorem inverseBessel_mem_h2 (f : L2Space E) : inverseBessel E f ∈ h2Domain E := by
  change MemSobolev 2 2 (toDistribution E (inverseBessel E f))
  rw [inverseBessel_toDistribution, memSobolev_besselPotential_iff]
  norm_num
  exact ⟨f, by simp [toDistribution]⟩

/-- Every H² function is in the range of this bounded inverse. -/
theorem exists_inverseBessel_eq (f : h2Domain E) :
    ∃ g : L2Space E, inverseBessel E g = f.1 := by
  obtain ⟨g, hg⟩ := f.2
  refine ⟨g, toDistribution_injective E ?_⟩
  rw [inverseBessel_toDistribution]
  change besselPotential E ℂ (-2) (Lp.toTemperedDistribution g) = _
  rw [← hg, besselPotential_besselPotential_apply]
  norm_num

/-- The actual range of the inverse Bessel operator is exactly H². -/
theorem inverseBessel_range : Set.range (inverseBessel E) = (h2Domain E : Set (L2Space E)) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact inverseBessel_mem_h2 E g
  · intro hf
    exact exists_inverseBessel_eq E ⟨f, hf⟩

/-- The inverse is injective because the Bessel operators compose to identity. -/
theorem inverseBessel_injective : Function.Injective (inverseBessel E) := by
  intro f g h
  apply toDistribution_injective E
  have hTD := congrArg (toDistribution E) h
  simp only [inverseBessel_toDistribution] at hTD
  have hinv := congrArg (besselPotential E ℂ 2) hTD
  simpa using hinv

/-- The Bessel order-two operator is identity plus the norm-squared Fourier
multiplier, with Mathlib's normalization kept explicit. -/
theorem besselPotential_two_eq (f : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 f = f +
      TemperedDistribution.fourierMultiplierCLM ℂ (fun x : E => Complex.ofReal (‖x‖ ^ 2)) f := by
  have hsymbol : (fun x : E => (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ)/2) : ℝ) : ℂ)) =
      (fun _ : E => (1 : ℂ)) + (fun x : E => Complex.ofReal (‖x‖ ^ 2)) := by
    ext x
    norm_num
  rw [besselPotential, hsymbol, TemperedDistribution.fourierMultiplierCLM_apply,
    smulLeftCLM_add (by fun_prop) (by fun_prop)]
  simp only [add_apply, fourierInv_add, smulLeftCLM_const,
    one_smul, fourierInv_fourier_eq, TemperedDistribution.fourierMultiplierCLM_apply]

/-- The genuine differential action is a real multiple of the order-two Bessel
operator minus identity. The factor (2π)² is essential. -/
theorem negative_laplacian_eq_besselPotential (f : 𝓢'(E, ℂ)) :
    -Δ f = (2 * Real.pi) ^ 2 • (besselPotential E ℂ 2 f - f) := by
  rw [besselPotential_two_eq, add_sub_cancel_left,
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM, neg_smul, neg_neg]

/-- The unique L² representative of the order-two Bessel image of an H²
function. Existence is precisely the ordinary H² membership condition. -/
def besselSource (f : h2Domain E) : L2Space E := Classical.choose f.2

theorem besselSource_toDistribution (f : h2Domain E) :
    toDistribution E (besselSource E f) = besselPotential E ℂ 2 (toDistribution E f.1) :=
  (Classical.choose_spec f.2).symm

theorem inverseBessel_besselSource (f : h2Domain E) :
    inverseBessel E (besselSource E f) = f.1 := by
  apply toDistribution_injective E
  rw [inverseBessel_toDistribution, besselSource_toDistribution,
    besselPotential_besselPotential_apply]
  norm_num

theorem besselSource_inverseBessel (f : L2Space E) :
    besselSource E ⟨inverseBessel E f, inverseBessel_mem_h2 E f⟩ = f := by
  apply toDistribution_injective E
  rw [besselSource_toDistribution, inverseBessel_toDistribution,
    besselPotential_besselPotential_apply]
  norm_num

theorem negativeLaplacian_besselSource (f : h2Domain E) :
    negativeLaplacian E f = (2 * Real.pi) ^ 2 • (besselSource E f - f.1) := by
  apply toDistribution_injective E
  rw [negativeLaplacian_toDistribution,
    (toDistribution E).map_smul_of_tower, map_sub, besselSource_toDistribution]
  exact negative_laplacian_eq_besselPotential E _

theorem negativeLaplacian_inverseBessel (f : L2Space E) :
    negativeLaplacian E ⟨inverseBessel E f, inverseBessel_mem_h2 E f⟩ =
      (2 * Real.pi) ^ 2 • (f - inverseBessel E f) := by
  rw [negativeLaplacian_besselSource, besselSource_inverseBessel]

/-- Symmetry of the genuine distributional negative Laplacian on H², derived
from the actual bounded real inverse Bessel multiplier. -/
theorem negativeLaplacian_symmetric (f g : h2Domain E) :
    ⟪negativeLaplacian E f, g.1⟫_ℂ = ⟪f.1, negativeLaplacian E g⟫_ℂ := by
  rw [negativeLaplacian_besselSource, negativeLaplacian_besselSource]
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_sub_left, inner_sub_right]
  have h := inverseBessel_symmetric E (besselSource E f) (besselSource E g)
  rw [inverseBessel_besselSource, inverseBessel_besselSource] at h
  rw [h]

theorem freeLaplacian_isFormalAdjoint :
    (freeLaplacian E).IsFormalAdjoint (freeLaplacian E) :=
  fun f g => negativeLaplacian_symmetric E ⟨f.1, f.2⟩ ⟨g.1, g.2⟩

/-- The real positive shift (−Δ+(2π)²) maps H² onto all of L². -/
theorem freeLaplacian_realShift_surjective :
    ∀ φ : L2Space E, ∃ ψ : (freeLaplacian E).domain,
      freeLaplacian E ψ + (((2 * Real.pi) ^ 2 : ℝ) : ℂ) • (ψ : L2Space E) = φ := by
  intro φ
  let c : ℝ := (2 * Real.pi) ^ 2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  refine ⟨⟨inverseBessel E (c⁻¹ • φ), inverseBessel_mem_h2 E (c⁻¹ • φ)⟩, ?_⟩
  change negativeLaplacian E
    ⟨inverseBessel E (c⁻¹ • φ), inverseBessel_mem_h2 E (c⁻¹ • φ)⟩ +
      (c : ℂ) • inverseBessel E (c⁻¹ • φ) = φ
  rw [negativeLaplacian_inverseBessel, Complex.coe_smul]
  change c • (c⁻¹ • φ - inverseBessel E (c⁻¹ • φ)) +
    c • inverseBessel E (c⁻¹ • φ) = φ
  rw [smul_sub, sub_add_cancel, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The actual continuum negative Laplacian is self-adjoint on precisely H². -/
theorem freeLaplacian_isSelfAdjoint : IsSelfAdjoint (freeLaplacian E) :=
  isSelfAdjoint_of_surjective_realShift (freeLaplacian E)
    (freeLaplacian_isFormalAdjoint E) (freeLaplacian_dense E) ((2 * Real.pi)^2)
    (freeLaplacian_realShift_surjective E)

theorem freeLaplacian_isClosed : (freeLaplacian E).IsClosed :=
  (freeLaplacian_isSelfAdjoint E).isClosed

/-- The explicitly defined Schrödinger operator agrees with bounded
perturbation of the actual partial negative Laplacian. -/
theorem schrodinger_eq_perturbation (V : E →ᵇ ℝ) :
    schrodinger V = (potentialOp V).toLinearMap +ᵥ freeLaplacian E := by
  apply LinearPMap.ext (f := schrodinger V)
    (g := (potentialOp V).toLinearMap +ᵥ freeLaplacian E) rfl
  intro x hf hg
  change negativeLaplacian E (⟨x, hf⟩ : h2Domain E) + potentialOp V x =
    potentialOp V x + negativeLaplacian E (⟨x, hg⟩ : h2Domain E)
  exact add_comm _ _

/-- Every bounded continuous real potential gives a self-adjoint continuum
Schrödinger operator on exactly the ordinary H² domain in complex L². -/
theorem schrodinger_isSelfAdjoint (V : E →ᵇ ℝ) : IsSelfAdjoint (schrodinger V) := by
  rw [schrodinger_eq_perturbation]
  exact isSelfAdjoint_bounded_perturbation (freeLaplacian_isSelfAdjoint E)
    (potentialOp_symmetric V)

theorem schrodinger_isClosed (V : E →ᵇ ℝ) : (schrodinger V).IsClosed :=
  (schrodinger_isSelfAdjoint E V).isClosed

end Cantor.Operators

#print axioms Cantor.Operators.inverseBessel_toDistribution
#print axioms Cantor.Operators.inverseBessel_range
#print axioms Cantor.Operators.negative_laplacian_eq_besselPotential
#print axioms Cantor.Operators.freeLaplacian_isSelfAdjoint
#print axioms Cantor.Operators.schrodinger_isSelfAdjoint
