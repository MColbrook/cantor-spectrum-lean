module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.LeadingCoefficient
public import Cantor.Operators.SquareRootAsymptotic

/-! # The derived whole-half-plane square-root coefficient

Compact Cauchy-transform decay is uniform at planar infinity, including
approaches close to the real boundary. Composing with the actual
principal square root therefore gives the full upper-half-plane
asymptotic, rather than only an imaginary-ray limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane MeasureTheory
open scoped Topology

theorem principal_sqrt_coordinates_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (z^((1/2:ℝ):ℂ)).re ∧ 0 < (z^((1/2:ℝ):ℂ)).im := by
  have harg0 : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
    (fun h => hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  have hargpi : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr (fun heq => by simpa [heq] using hz)
  have hp : 0 < ‖z‖^(1/2:ℝ) := Real.rpow_pos_of_pos hnorm _
  rw [Complex.cpow_ofReal_re,Complex.cpow_ofReal_im]
  constructor
  · exact mul_pos hp (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩)
  · exact mul_pos hp (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))

theorem principal_sqrt_sq (z : ℂ) : (z^((1/2:ℝ):ℂ))^2 = z := by
  simpa using (Complex.cpow_nat_inv_pow z (n:=2) (by norm_num))

theorem squarePickLift_quotient_limit {F : ℂ → ℂ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] {beta B : ℝ} (hB : 0 ≤ B)
    (hs : mu (Icc (-B) B)ᶜ = 0)
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      squarePickLift F z = (beta:ℂ)*z+resolventTransform mu z) :
    Tendsto (fun z => squarePickLift F z/z)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 (beta:ℂ)) := by
  have hzero := (Cantor.Operators.tendsto_resolventTransform_cobounded_of_compact_support
    mu hB hs).mul tendsto_inv₀_cobounded
  have hlim := hzero.const_add (beta:ℂ)
  simp only [mul_zero,add_zero] at hlim
  apply (hlim.mono_left inf_le_left).congr'
  change ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
    (beta:ℂ)+resolventTransform mu z*z⁻¹ = squarePickLift F z/z
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun z hz => by
    have hzn : z ≠ 0 := fun heq => by simpa [heq] using (show 0 < z.im from hz)
    rw [hrep z hz]
    field_simp)

namespace Data

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem exists_positive_sqrt_coefficient {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    ∃ beta : ℝ, 0 < beta ∧ Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 (beta:ℂ)) := by
  obtain ⟨mu,beta,B,hmu,hB,hbeta,hs,hrep⟩ :=
    D.exists_squarePickLift_positive_representation hFc hFd hFU hF0 hFinf
  letI : IsFiniteMeasure mu := hmu
  have harg : Tendsto (fun z : ℂ => z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
    apply tendsto_inf.mpr
    refine ⟨Cantor.Operators.tendsto_principal_sqrt_cobounded.mono_left inf_le_left,?_⟩
    apply tendsto_principal.mpr
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => (principal_sqrt_coordinates_pos hz).2)
  refine ⟨beta,hbeta,?_⟩
  apply ((squarePickLift_quotient_limit hB.le hs hrep).comp harg).congr'
  change ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
    squarePickLift F (z^((1/2:ℝ):ℂ))/(z^((1/2:ℝ):ℂ)) = F z/z^((1/2:ℝ):ℂ)
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun z hz => by
    rw [squarePickLift_of_re_nonneg F (principal_sqrt_coordinates_pos hz).1.le,
      principal_sqrt_sq])

end Data

#print axioms principal_sqrt_coordinates_pos
#print axioms principal_sqrt_sq
#print axioms squarePickLift_quotient_limit
#print axioms Data.exists_positive_sqrt_coefficient

end Cantor.InverseSpectral.Comb
