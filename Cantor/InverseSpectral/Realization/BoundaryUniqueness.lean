module

public import TauCeti.Analysis.Complex.Radial.Uniqueness
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Cayley
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Boundary uniqueness on the real line

A bounded holomorphic upper-half-plane function which is nonzero at `i`
cannot have zero nontangential boundary values on a measurable set of positive
Lebesgue measure. This proves the real-line form directly from the genuine
F. and M. Riesz radial uniqueness theorem on the disk. The transfer of null
sets uses the exact Cayley-angle derivative and the actual change-of-variable
formula, rather than silently replacing circle measure by line measure.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Topology

theorem measure_zero_of_bounded_upper_boundary_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hbound : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖F z‖ ≤ 1)
    (hne : F I ≠ 0) {Z : Set ℝ} (hZ : MeasurableSet Z)
    (hlim : ∀ x∈Z, Tendsto F (nontangentialFilter 1 x) (𝓝 0)) : volume Z = 0 := by
  let D : ℂ → ℂ := fun w => F (I*(1+w)/(1-w))
  have hD : DifferentiableOn ℂ D (ball 0 1) := hF.comp_I_mul_one_add_div_one_sub
  have hDnorm : ∀ w∈ball (0 : ℂ) 1, ‖D w‖ ≤ 1 :=
    fun w hw => hbound _ (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)
  have hangle : volume (cayleyAngle '' Z) = 0 := by
    by_contra hpositive
    have hradial : ∀ theta ∈ cayleyAngle '' Z,
        Tendsto (fun r => D (circleMap 0 r theta)) (𝓝[<] 1) (𝓝 0) := by
      rintro _ ⟨x,hx,rfl⟩
      have h := (hlim x hx).comp
        (tendsto_I_mul_one_add_div_one_sub_nontangentialFilter x zero_lt_one)
      have heq (r : ℝ) : circleMap (0 : ℂ) r (cayleyAngle x) =
          (r : ℂ)*(((x : ℂ)-I)/((x : ℂ)+I)) := by
        simp only [circleMap, zero_add, exp_cayleyAngle_mul_I]
      exact h.congr fun r => by rw [heq]; rfl
    have hz := eqOn_const_ball_of_tendsto_circleMap hD hDnorm hpositive hradial
    apply hne
    simpa only [D, mem_ball_zero_iff, norm_zero, zero_lt_one, add_zero, sub_zero,
      div_one, mul_one] using hz (show (0 : ℂ) ∈ ball 0 1 by norm_num)
  have hchange := integral_image_eq_integral_abs_deriv_smul hZ
    (fun x _ => (hasDerivAt_cayleyAngle x).hasDerivWithinAt) cayleyAngle_injective.injOn
    (fun _ : ℝ => (1 : ℝ))
  have himage : ∫ x in cayleyAngle '' Z, (1 : ℝ) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hangle, integral_zero_measure]
  have hzero : ∫ x in Z, |2*(1+x^2)⁻¹| = 0 := by
    simpa only [smul_eq_mul, mul_one, himage] using hchange.symm
  have hint : Integrable (fun x : ℝ => |2*(1+x^2)⁻¹|) (volume.restrict Z) := by
    change IntegrableOn (fun x : ℝ => |2*(1+x^2)⁻¹|) Z volume
    exact (integrable_inv_one_add_sq.const_mul (2 : ℝ)).abs.integrableOn
  have hae : ∀ᵐ x ∂volume.restrict Z, |2*(1+x^2)⁻¹| = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hint).mp hzero
  have hfalse : ∀ᵐ x ∂volume.restrict Z, False := hae.mono fun x hx => by
    have hpos : 0 < |2*(1+x^2)⁻¹| := abs_pos.mpr (ne_of_gt (by positivity))
    exact hpos.ne' hx
  have hmeasure : (volume.restrict Z) univ = 0 := by simpa using ae_iff.mp hfalse
  simpa using hmeasure

/-- The measurable boundary trace of a bounded holomorphic function nonzero
at `i` is nonzero almost everywhere. The exceptional convergence set is
enlarged to a genuine measurable null set before applying boundary uniqueness. -/
theorem ae_ne_zero_bounded_upper_boundary {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hbound : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖F z‖ ≤ 1)
    (hne : F I ≠ 0) {b : ℝ → ℂ} (hmeas : Measurable b)
    (hlim : ∀ᵐ x : ℝ ∂volume, ∀ alpha : ℝ,
      Tendsto F (nontangentialFilter alpha x) (𝓝 (b x))) :
    ∀ᵐ x : ℝ ∂volume, b x ≠ 0 := by
  let N : Set ℝ := {x | ¬∀ alpha : ℝ, Tendsto F (nontangentialFilter alpha x) (𝓝 (b x))}
  have hN : volume N = 0 := ae_iff.mp hlim
  let W := toMeasurable volume N
  have hWmeas : MeasurableSet W := measurableSet_toMeasurable _ _
  have hW : volume W = 0 := (measure_toMeasurable N).trans hN
  let Z : Set ℝ := {x | b x=0} \ W
  have hZmeas : MeasurableSet Z := (hmeas (measurableSet_singleton 0)).diff hWmeas
  have hZ : volume Z = 0 := measure_zero_of_bounded_upper_boundary_zero hF hbound hne hZmeas (by
    intro x hx
    have hgood : ∀ alpha : ℝ, Tendsto F (nontangentialFilter alpha x) (𝓝 (b x)) := by
      by_contra hbad
      exact hx.2 (subset_toMeasurable volume N hbad)
    have hbx : b x=0 := hx.1
    rw [← hbx]
    exact hgood 1)
  have hzero : volume {x | b x=0} = 0 := measure_mono_null
    (show {x | b x=0} ⊆ Z ∪ W by
      intro x hx
      by_cases hxW : x∈W
      · exact Or.inr hxW
      · exact Or.inl ⟨hx,hxW⟩)
    (measure_union_null hZ hW)
  exact ae_iff.mpr (by simpa only [not_not] using hzero)

#print axioms measure_zero_of_bounded_upper_boundary_zero
#print axioms ae_ne_zero_bounded_upper_boundary

end Cantor.InverseSpectral.Realization
