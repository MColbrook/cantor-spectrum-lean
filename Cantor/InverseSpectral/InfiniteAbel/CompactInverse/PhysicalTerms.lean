module

public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.ActualInverse
public import Cantor.InverseSpectral.InfiniteAbel.IntrinsicPhysicalFlow
public import Cantor.InverseSpectral.Realization.FiniteBandLimitByMass

/-! # Whole-line trace terms with the same physical character frequencies

Uniform inverse convergence is evaluated on one fixed full character
flow. Consequently each trace term converges in the bounded-continuous
function norm on the whole real line, with no restriction to compact
spatial intervals and no rational independence assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter Set
open scoped Topology BigOperators BoundedContinuousFunction

def productCharacterFlow {J : Type*} (omega : J → ℝ) : ℝ →+ (J → AddCircle (1 : ℝ)) where
  toFun x j := ((omega j*x : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp only [mul_add, AddCircle.coe_add, Pi.add_apply]

theorem continuous_productCharacterFlow {J : Type*} (omega : J → ℝ) :
    Continuous (productCharacterFlow omega) := by
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id)

def inverseCosine (e : Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ))) (j : ℕ) :
    (ℕ → AddCircle (1 : ℝ)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t => (e.symm t j).cos,
      Real.Angle.continuous_cos.comp ((continuous_apply j).comp e.symm.continuous)⟩

theorem norm_inverseCosine_le_one (e : Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ))) (j : ℕ) :
    ‖inverseCosine e j‖ ≤ 1 := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro t
  exact abs_le.mpr (angle_cos_bounds _)

theorem tendsto_inverseCosine {e : ℕ → Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ))}
    {f : Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ))}
    (h : TendstoUniformly (fun n t => (e n).symm t) f.symm atTop) (j : ℕ) :
    Tendsto (fun n => inverseCosine (e n) j) atTop (𝓝 (inverseCosine f j)) := by
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
  have hc : UniformContinuous (fun theta : Divisors ℕ => (theta j).cos) :=
    CompactSpace.uniformContinuous_of_continuous
      (Real.Angle.continuous_cos.comp (continuous_apply j))
  exact hc.comp_tendstoUniformly h

def inverseTraceTerm (e : Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ)))
    (omega : ℕ → ℝ) (width : ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  width • (inverseCosine e j).compContinuous ⟨productCharacterFlow omega, continuous_productCharacterFlow omega⟩

theorem norm_inverseTraceTerm_le (e : Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ)))
    (omega : ℕ → ℝ) {width : ℝ} (hw : 0 ≤ width) (j : ℕ) :
    ‖inverseTraceTerm e omega width j‖ ≤ width := by
  rw [inverseTraceTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left
    ((BoundedContinuousFunction.norm_compContinuous_le ..).trans (norm_inverseCosine_le_one e j)) hw).trans_eq
      (mul_one width)

theorem tendsto_inverseTraceTerm {e : ℕ → Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ))}
    {f : Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ))}
    (h : TendstoUniformly (fun n t => (e n).symm t) f.symm atTop)
    (omega : ℕ → ℝ) {w : ℕ → ℝ} {width : ℝ} (hw : Tendsto w atTop (𝓝 width)) (j : ℕ) :
    Tendsto (fun n => inverseTraceTerm (e n) omega (w n) j) atTop
      (𝓝 (inverseTraceTerm f omega width j)) := by
  exact hw.smul
    ((BoundedContinuousFunction.compContinuousCLM ℝ ℝ
      ⟨productCharacterFlow omega, continuous_productCharacterFlow omega⟩).continuous.tendsto _ |>.comp
        (tendsto_inverseCosine h j))

#print axioms continuous_productCharacterFlow
#print axioms norm_inverseCosine_le_one
#print axioms tendsto_inverseCosine
#print axioms norm_inverseTraceTerm_le
#print axioms tendsto_inverseTraceTerm

end Cantor.InverseSpectral.InfiniteAbel
