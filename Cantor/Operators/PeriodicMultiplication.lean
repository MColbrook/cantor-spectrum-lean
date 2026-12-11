module

public import Cantor.Operators.PeriodicReduction
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# Multiplication and the genuine antiperiodic subspace

Real continuous multiplication commutes with any circle translation that
fixes its potential. In particular a potential of period T/2 preserves the
actual antiperiodic L² subspace on the double cover of period T.
-/

@[expose] public noncomputable section

attribute [local instance 2000] NormedSpace.toModule

local instance periodicMultiplication_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open MeasureTheory TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

/-- Complexification of the actual real continuous periodic potential. -/
def complexPeriodicPotential (V : C(AddCircle T, ℝ)) : C(AddCircle T, ℂ) :=
  ⟨fun x => (V x : ℂ), Complex.continuous_ofReal.comp V.continuous⟩

theorem circle_toLp_ofContinuousMap (f : C(AddCircle T, ℂ)) :
    toLpₗᵢ T (ofContinuousMap T f) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f := by
  apply (toLpₗᵢ T).symm.injective
  apply CircleSobolev.ext
  funext n
  rw [LinearIsometryEquiv.symm_apply_apply, coeff_toLpₗᵢ_symm,
    coeff_ofContinuousMap, AddCircle.fourierCoeff_toLp]

/-- On classes of continuous loops, the actual L² multiplication is the usual
pointwise multiplication of continuous functions. -/
theorem periodicPotentialOp_ofContinuousMap (V : C(AddCircle T, ℝ))
    (f : C(AddCircle T, ℂ)) :
    periodicPotentialOp V (ofContinuousMap T f) =
      ofContinuousMap T (complexPeriodicPotential V * f) := by
  apply (toLpₗᵢ T).injective
  rw [circle_toLp_ofContinuousMap]
  apply Lp.ext
  have h := periodicPotentialOp_ae V (ofContinuousMap T f)
  rw [circle_toLp_ofContinuousMap] at h
  filter_upwards [h,
    ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) f,
    ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle) (𝕜 := ℂ)
      (complexPeriodicPotential V * f)] with x hV hf hprod
  rw [hV, hf, hprod]
  rfl

/-- Translation invariance of the potential gives genuine L² commutation. -/
theorem periodicPotentialOp_rotate (V : C(AddCircle T, ℝ)) {θ : AddCircle T}
    (hV : ∀ x, V (x + θ) = V x) (a : PeriodicL2) :
    periodicPotentialOp V (rotate θ a) = rotate θ (periodicPotentialOp V a) := by
  have hcont (f : C(AddCircle T, ℂ)) :
      periodicPotentialOp V (rotate θ (ofContinuousMap T f)) =
        rotate θ (periodicPotentialOp V (ofContinuousMap T f)) := by
    rw [rotate_ofContinuousMap, periodicPotentialOp_ofContinuousMap,
      periodicPotentialOp_ofContinuousMap, rotate_ofContinuousMap]
    congr 1
    ext x
    simp [complexPeriodicPotential, hV]
  have h := (denseRange_ofContinuousMap T).equalizer
    ((periodicPotentialOp V).continuous.comp (rotate θ).continuous)
    ((rotate θ).continuous.comp (periodicPotentialOp V).continuous) (funext hcont)
  exact congrFun h a

/-- A potential of half the double-cover period maps actual antiperiodic L²
functions to actual antiperiodic L² functions. -/
theorem periodicPotentialOp_mem_antiperiodic (V : C(AddCircle T, ℝ))
    (hV : ∀ x, V (x + (T / 2 : ℝ)) = V x) {a : PeriodicL2}
    (ha : a ∈ antiperiodic 0 ℂ) :
    periodicPotentialOp V a ∈ antiperiodic 0 ℂ := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  apply (rotate_half_period_eq_neg_iff hT).mp
  rw [← periodicPotentialOp_rotate V hV a,
    (rotate_half_period_eq_neg_iff hT).mpr ha, map_neg]

end Cantor.Operators

#print axioms Cantor.Operators.periodicPotentialOp_rotate
#print axioms Cantor.Operators.periodicPotentialOp_mem_antiperiodic
