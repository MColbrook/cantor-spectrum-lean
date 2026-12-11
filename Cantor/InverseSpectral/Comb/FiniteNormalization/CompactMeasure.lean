module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.LiftBoundary
public import TauCeti.Analysis.Complex.Pick.Herglotz.Finite
public import Mathlib.MeasureTheory.Measure.Support

/-! # A genuine compact measure for an arbitrary finite-comb lift

This generalizes the measure construction of `FinitePickMeasure`. The
actual exterior boundary rays force compact support of the canonical
Nevanlinna measure. The unsubtracted resolvent measure is consequently
finite. No measure representation is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane MeasureTheory
open scoped Topology ENNReal

theorem squarePickLift_measure_support {F : ℂ → ℂ} {rho : Measure ℝ}
    [IsFiniteMeasure rho] {beta c R : ℝ} (hR : 0 < R)
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (htail : ∀ t : ℝ, R ≤ t → (F (t:ℂ)).im = 0)
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      squarePickLift F z = (beta:ℂ)*z+∫ x, nevanlinnaKernel z x ∂rho+(c:ℂ)) :
    rho.support ⊆ Icc (-(R+1)) (R+1) := by
  intro x hx
  by_contra hxI
  have hpos := (Measure.mem_support_iff_forall x).mp hx
  by_cases hxright : R+1 < x
  · let a := (R+1+x)/2
    let b := x+1
    have hab : a < b := by dsimp [a,b];linarith
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds
      (by dsimp [a];linarith) (by dsimp [b];linarith)
    have hz := squarePickLift_measure_Icc_zero hR hFc htail hrep hab
      (Or.inl (by dsimp [a];linarith))
    exact (hpos _ hnhds).ne' hz
  · have hxleft : x < -(R+1) := by
      by_contra hl
      exact hxI ⟨le_of_not_gt hl,le_of_not_gt hxright⟩
    let a := x-1
    let b := (x-(R+1))/2
    have hab : a < b := by dsimp [a,b];linarith
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds
      (by dsimp [a];linarith) (by dsimp [b];linarith)
    have hz := squarePickLift_measure_Icc_zero hR hFc htail hrep hab
      (Or.inr (by dsimp [b];linarith))
    exact (hpos _ hnhds).ne' hz

namespace Data

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem exists_squarePickLift_compact_representation {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    ∃ (mu : Measure ℝ) (alpha beta B : ℝ), IsFiniteMeasure mu ∧ 0 < B ∧ 0 ≤ beta ∧
      mu (Icc (-B) B)ᶜ = 0 ∧ ∀ z ∈ upperHalfPlaneSet,
        squarePickLift F z = (alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z := by
  obtain ⟨R,hR,htail⟩ := D.exists_real_positive_boundary_tail hFc hFd hFU hF0 hFinf
  obtain ⟨rho,beta,hrho,hbeta,hrep⟩ := exists_isFiniteMeasure_eq_nevanlinnaKernel_add
    (D.differentiableOn_squarePickLift hFc hFd hFU hF0 hFinf)
    (fun z hz => D.squarePickLift_im_nonneg hFc hFU hz)
  letI : IsFiniteMeasure rho := hrho
  have hsupport := squarePickLift_measure_support hR hFc htail hrep
  have hnull : rho (Icc (-(R+1)) (R+1))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsupport) rho.measure_compl_support
  let mu := rho.withDensity (fun t : ℝ => ENNReal.ofReal (1+t^2))
  have hmunull : mu (Icc (-(R+1)) (R+1))ᶜ = 0 :=
    (withDensity_absolutelyContinuous _ _) hnull
  have hmem : ∀ᵐx ∂rho, x ∈ Icc (-(R+1)) (R+1) := ae_iff.mpr hnull
  have hweight : ∀ᵐx ∂rho, ENNReal.ofReal (1+x^2) ≤ ENNReal.ofReal (1+(R+1)^2) := by
    filter_upwards [hmem] with x hx
    apply ENNReal.ofReal_le_ofReal
    nlinarith [hx.1,hx.2]
  have hmuMass : mu univ ≤ ENNReal.ofReal (1+(R+1)^2)*rho univ := by
    dsimp only [mu]
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    simpa only [lintegral_const] using lintegral_mono_ae hweight
  letI : IsFiniteMeasure mu :=
    ⟨hmuMass.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  let alpha : ℝ := (squarePickLift F I).re-∫t : ℝ, t/(1+t^2) ∂mu
  refine ⟨mu,alpha,beta,R+1,inferInstance,by linarith,hbeta,hmunull,?_⟩
  intro z hz
  have hcast (t : ℝ) : (t:ℂ)/(1+(t:ℂ)^2) = ((t/(1+t^2):ℝ):ℂ) := by push_cast;rfl
  have hcorrection : (∫t : ℝ, (t:ℂ)/(1+(t:ℂ)^2) ∂mu) =
      (((∫t : ℝ, t/(1+t^2) ∂mu):ℝ):ℂ) := by
    simp_rw [hcast]
    exact integral_complex_ofReal
  rw [hrep z hz,← Measure.integral_subtractedResolventKernel_withDensity rho hz.ne',
    integral_subtractedResolventKernel_eq hz.ne',hcorrection]
  simp only [alpha,Complex.ofReal_sub,mu]
  ring

end Data

#print axioms squarePickLift_measure_support
#print axioms Data.exists_squarePickLift_compact_representation

end Cantor.InverseSpectral.Comb
