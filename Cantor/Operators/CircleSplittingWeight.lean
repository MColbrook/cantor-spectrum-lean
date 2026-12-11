module

public import Cantor.Operators.RealPeriodicClass

/-! A genuine continuous circle potential separates two actual L² state
expectations. This adapts the normalized-squares variance construction in
Cantor.ThinSpectrum.GapOpeningPerturbation to the actual normalized Haar
Hilbert model, using proved Parseval identities instead of a measure oracle. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance circleSplittingWeight_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev MeasureTheory
open scoped InnerProductSpace

variable {T : ℝ} [Fact (0 < T)]

def circleSplittingWeight (f g : C(AddCircle T, ℝ)) (nf ng : ℝ) : C(AddCircle T, ℝ) :=
  nf⁻¹ • (f*f) - ng⁻¹ • (g*g)

theorem circleSplittingWeight_apply (f g : C(AddCircle T, ℝ)) (nf ng : ℝ) (x : AddCircle T) :
    circleSplittingWeight f g nf ng x = (f x)^2/nf - (g x)^2/ng := by
  simp [circleSplittingWeight, pow_two, div_eq_mul_inv, mul_comm]

theorem circleSplittingWeight_variance_identity (f g : C(AddCircle T, ℝ)) (nf ng : ℝ) :
    (∫ x, (circleSplittingWeight f g nf ng x)^2 ∂AddCircle.haarAddCircle) =
      (∫ x, circleSplittingWeight f g nf ng x * (f x)^2 ∂AddCircle.haarAddCircle)/nf -
      (∫ x, circleSplittingWeight f g nf ng x * (g x)^2 ∂AddCircle.haarAddCircle)/ng := by
  let W := circleSplittingWeight f g nf ng
  have hfi : Integrable (fun x => (W x*(f x)^2)/nf) AddCircle.haarAddCircle :=
    ((W.continuous.mul (f.continuous.pow 2)).div_const nf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun x => (W x*(g x)^2)/ng) AddCircle.haarAddCircle :=
    ((W.continuous.mul (g.continuous.pow 2)).div_const ng).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, (W x*(f x)^2)/nf - (W x*(g x)^2)/ng ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change (W x)^2 = _
        have hW : W x = (f x)^2/nf - (g x)^2/ng := circleSplittingWeight_apply f g nf ng x
        simp only [hW]
        ring
    _ = _ := by rw [integral_sub hfi hgi, integral_div, integral_div]

theorem circleSplittingWeight_variance_pos (f g : C(AddCircle T, ℝ)) {nf ng : ℝ}
    (hng : 0 < ng) (hf0 : f 0 = 0) (hg0 : g 0 ≠ 0) :
    0 < ∫ x, (circleSplittingWeight f g nf ng x)^2 ∂AddCircle.haarAddCircle := by
  have hW0 : circleSplittingWeight f g nf ng 0 ≠ 0 := by
    have hpos : 0 < (g 0)^2/ng := div_pos (sq_pos_of_ne_zero hg0) hng
    rw [circleSplittingWeight_apply, hf0]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_sub]
    linarith
  have hW : circleSplittingWeight f g nf ng ≠ 0 := by
    intro h
    apply hW0
    rw [h]
    rfl
  rw [← norm_realPeriodicClass_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (realPeriodicClass_ne_zero _ hW))

theorem exists_small_circle_separating_potential (f g : C(AddCircle T, ℝ))
    (hf0 : f 0 = 0) (hg0 : g 0 ≠ 0) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ W : C(AddCircle T, ℝ), ‖W‖ < epsilon ∧
      Complex.re ⟪periodicPotentialOp W (realPeriodicClass f), realPeriodicClass f⟫_ℂ /
        ‖realPeriodicClass f‖^2 ≠
      Complex.re ⟪periodicPotentialOp W (realPeriodicClass g), realPeriodicClass g⟫_ℂ /
        ‖realPeriodicClass g‖^2 := by
  let nf := ‖realPeriodicClass f‖^2
  let ng := ‖realPeriodicClass g‖^2
  let W := circleSplittingWeight f g nf ng
  let c := epsilon/(2*(‖W‖+1))
  have hc : 0 < c := div_pos hepsilon (by nlinarith [norm_nonneg W])
  have hgNe : g ≠ 0 := by intro h; apply hg0; rw [h]; rfl
  have hng : 0 < ng := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (realPeriodicClass_ne_zero g hgNe))
  refine ⟨c • W, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by nlinarith [norm_nonneg W] : 0 < 2*(‖W‖+1))).mpr
    nlinarith [norm_nonneg W]
  · rw [realPeriodicClass_multiplication_expectation, realPeriodicClass_multiplication_expectation]
    have hvar := circleSplittingWeight_variance_pos f g (nf := nf) (ng := ng) hng hf0 hg0
    rw [circleSplittingWeight_variance_identity] at hvar
    have hscaled :
        (∫ x, (c • W) x*(f x)^2 ∂AddCircle.haarAddCircle)/nf -
        (∫ x, (c • W) x*(g x)^2 ∂AddCircle.haarAddCircle)/ng =
        c*((∫ x, W x*(f x)^2 ∂AddCircle.haarAddCircle)/nf -
          (∫ x, W x*(g x)^2 ∂AddCircle.haarAddCircle)/ng) := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, integral_const_mul]
      ring
    intro heq
    have hzero : (∫ x, (c • W) x*(f x)^2 ∂AddCircle.haarAddCircle)/nf -
        (∫ x, (c • W) x*(g x)^2 ∂AddCircle.haarAddCircle)/ng = 0 := sub_eq_zero.mpr heq
    rw [hscaled] at hzero
    exact (mul_pos hc hvar).ne' hzero

end Cantor.Operators

#print axioms Cantor.Operators.circleSplittingWeight_variance_identity
#print axioms Cantor.Operators.exists_small_circle_separating_potential
