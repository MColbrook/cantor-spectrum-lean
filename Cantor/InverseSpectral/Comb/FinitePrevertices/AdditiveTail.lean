module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.SlitPrevertices
public import Cantor.Operators.FiniteMartinInfinity

/-! # The genuine additive Martin normalization of arbitrary finite combs

The actual compact Nevanlinna measure has linear coefficient one once
the square-root scale is fixed. Its planar decay, including the actual
real exterior boundary, proves that the evenly reflected imaginary part
differs from the free Martin function by a quantity tending to zero.
This is the additive normalization needed for honest harmonic uniqueness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary Cantor.Operators
open scoped Topology

theorem sqrt_ratio_limit_of_lift_representation {F : ℂ → ℂ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] {beta B : ℝ} (hB : 0 ≤ B)
    (hs : mu (Icc (-B) B)ᶜ = 0)
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      squarePickLift F z = (beta:ℂ)*z+resolventTransform mu z) :
    Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 (beta:ℂ)) := by
  have harg : Tendsto (fun z : ℂ => z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_principal_sqrt_cobounded.mono_left inf_le_left,tendsto_principal.mpr ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => (principal_sqrt_coordinates_pos hz).2)
  apply ((squarePickLift_quotient_limit hB hs hrep).comp harg).congr'
  change ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
    squarePickLift F (z^((1/2:ℝ):ℂ))/(z^((1/2:ℝ):ℂ)) = F z/z^((1/2:ℝ):ℂ)
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun z hz => by
    rw [squarePickLift_of_re_nonneg F (principal_sqrt_coordinates_pos hz).1.le,
      principal_sqrt_sq])

namespace Data

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem exists_normalized_lift_representation {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) :
    ∃ (mu : Measure ℝ) (B : ℝ), IsFiniteMeasure mu ∧ 0 < B ∧
      mu (Icc (-B) B)ᶜ = 0 ∧ ∀ z ∈ upperHalfPlaneSet,
        squarePickLift F z = z+resolventTransform mu z := by
  obtain ⟨mu,beta,B,hmu,hB,hbeta,hs,hrep⟩ :=
    D.exists_squarePickLift_positive_representation hFc hFd hFU hF0 hFinf
  letI : IsFiniteMeasure mu := hmu
  have hbetaone : beta = 1 := by
    have hc : (beta:ℂ) = 1 :=
      tendsto_nhds_unique (sqrt_ratio_limit_of_lift_representation hB.le hs hrep) hFas
    exact_mod_cast hc
  refine ⟨mu,B,hmu,hB,hs,?_⟩
  simpa only [hbetaone,Complex.ofReal_one,one_mul] using hrep

theorem tendsto_squarePickLift_im_sub_im_closed {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) :
    Tendsto (fun w => (squarePickLift F w).im-w.im)
      (cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (𝓝 0) := by
  obtain ⟨mu,B,hmu,hB,hs,hrep⟩ := D.exists_normalized_lift_representation
    hFc hFd hFU hF0 hFinf hFas
  letI : IsFiniteMeasure mu := hmu
  have hdecay : Tendsto (fun w => squarePickLift F w-w)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
    apply ((tendsto_resolventTransform_cobounded_of_compact_support mu hB.le hs).mono_left inf_le_left).congr'
    change ∀ᶠ w in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
      resolventTransform mu w = squarePickLift F w-w
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun w hw => by rw [hrep w hw,add_sub_cancel_left])
  obtain ⟨R,hR,htail⟩ := D.exists_real_positive_boundary_tail hFc hFd hFU hF0 hFinf
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have h := Metric.tendsto_nhds.mp hdecay epsilon hepsilon
  change ∀ᶠ w in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
    dist (squarePickLift F w-w) 0 < epsilon at h
  rw [eventually_inf_principal] at h
  rw [eventually_inf_principal]
  filter_upwards [h,tendsto_norm_cobounded_atTop.eventually_gt_atTop (R+1)]
    with w hw hnorm hwclosed
  by_cases hwpos : 0 < w.im
  · have hsmall : ‖squarePickLift F w-w‖ < epsilon := by
      simpa only [dist_zero_right] using hw hwpos
    simpa only [Real.dist_eq,Complex.dist_eq,sub_zero,Complex.sub_im] using
      (Complex.abs_im_le_norm (squarePickLift F w-w)).trans_lt hsmall
  · have hwim : w.im = 0 := le_antisymm (le_of_not_gt hwpos) hwclosed
    have hwreal : w = (w.re:ℂ) := Complex.ext (by simp) (by simp [hwim])
    have hreal := squarePickLift_real_exterior hR htail (x := w.re) (by
      rw [hwreal,Complex.norm_real,Real.norm_eq_abs] at hnorm
      exact hnorm.le)
    rw [hwreal,hreal]
    simpa using hepsilon

theorem tendsto_even_imaginary_sub_freeMartin {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) :
    Tendsto (fun z => evenImaginaryExtension F z-freeMartin z) (cobounded ℂ) (𝓝 0) := by
  have hroot : Tendsto (fun z => Complex.sqrt (upperFold z)) (cobounded ℂ)
      (cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) := by
    apply tendsto_inf.mpr
    exact ⟨tendsto_sqrt_upperFold_cobounded,tendsto_principal.mpr
      (Eventually.of_forall (fun z => sqrt_im_nonneg_of_im_nonneg (upperFold_im_nonneg z)))⟩
  have h := (D.tendsto_squarePickLift_im_sub_im_closed hFc hFd hFU hF0 hFinf hFas).comp hroot
  convert! h using 1
  funext z
  dsimp only [Function.comp_apply,evenImaginaryExtension,freeMartin]
  rw [squarePickLift_of_re_nonneg F (sqrt_re_nonneg _)]
  have hs : (Complex.sqrt (upperFold z))^2 = upperFold z :=
    Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
  rw [hs]

#print axioms exists_normalized_lift_representation
#print axioms tendsto_squarePickLift_im_sub_im_closed
#print axioms tendsto_even_imaginary_sub_freeMartin

end Data

#print axioms sqrt_ratio_limit_of_lift_representation

end Cantor.InverseSpectral.Comb
