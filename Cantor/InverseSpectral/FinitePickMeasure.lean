module

public import Cantor.InverseSpectral.FinitePickBoundary
public import TauCeti.Analysis.Complex.Pick.Herglotz.Finite

/-! # A genuine compactly supported finite measure for the finite Pick lift

The representation is canonical Nevanlinna theory. The actual real exterior
boundary rays annihilate its exterior measure, and compact support makes
the unsubtracted representing measure finite. No representing-measure
existence, support or finiteness hypothesis is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set TauCeti UpperHalfPlane MeasureTheory
open scoped BigOperators Topology ENNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem finitePickMeasure_support_subset {rho : Measure ℝ} [IsFiniteMeasure rho] {beta c : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,
      D.finitePickLift z=(beta:ℂ)*z+∫x, nevanlinnaKernel z x ∂rho+(c:ℂ)) :
    rho.support⊆Icc (-D.pickSupportRadius) D.pickSupportRadius := by
  intro x hx
  by_contra hxI
  have hpos := (Measure.mem_support_iff_forall x).mp hx
  by_cases hxright : D.pickSupportRadius<x
  · let a := (D.pickSupportRadius+x)/2
    let b := x+1
    have hab : a<b := by dsimp [a,b];linarith
    have hnhds : Icc a b∈𝓝 x := Icc_mem_nhds (by dsimp [a];linarith) (by dsimp [b];linarith)
    have hz := D.finitePickMeasure_Icc_zero hrep hab (Or.inl (by dsimp [a];linarith))
    exact (hpos _ hnhds).ne' hz
  · have hxleft : x< -D.pickSupportRadius := by
      by_contra hl
      exact hxI ⟨le_of_not_gt hl,le_of_not_gt hxright⟩
    let a := x-1
    let b := (x-D.pickSupportRadius)/2
    have hab : a<b := by dsimp [a,b];linarith
    have hnhds : Icc a b∈𝓝 x := Icc_mem_nhds (by dsimp [a];linarith) (by dsimp [b];linarith)
    have hz := D.finitePickMeasure_Icc_zero hrep hab (Or.inr (by dsimp [b];linarith))
    exact (hpos _ hnhds).ne' hz

theorem exists_finitePickLift_resolvent_representation :
    ∃ (mu : Measure ℝ) (alpha beta : ℝ), IsFiniteMeasure mu ∧ 0≤beta ∧
      mu (Icc (-D.pickSupportRadius) D.pickSupportRadius)ᶜ=0 ∧
      ∀z∈upperHalfPlaneSet,
        D.finitePickLift z=(alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z := by
  obtain ⟨rho,beta,hrho,hbeta,hrep⟩ := exists_isFiniteMeasure_eq_nevanlinnaKernel_add
    D.differentiableOn_finitePickLift (fun z hz => D.finitePickLift_im_nonneg hz)
  letI : IsFiniteMeasure rho := hrho
  have hsupport := D.finitePickMeasure_support_subset hrep
  have hnull : rho (Icc (-D.pickSupportRadius) D.pickSupportRadius)ᶜ=0 :=
    measure_mono_null (compl_subset_compl.mpr hsupport) rho.measure_compl_support
  let mu := rho.withDensity (fun t : ℝ => ENNReal.ofReal (1+t^2))
  have hmunull : mu (Icc (-D.pickSupportRadius) D.pickSupportRadius)ᶜ=0 :=
    (withDensity_absolutelyContinuous _ _) hnull
  have hmem : ∀ᵐx ∂rho, x∈Icc (-D.pickSupportRadius) D.pickSupportRadius := ae_iff.mpr hnull
  have hweight : ∀ᵐx ∂rho, ENNReal.ofReal (1+x^2)≤ENNReal.ofReal (1+D.pickSupportRadius^2) := by
    filter_upwards [hmem] with x hx
    apply ENNReal.ofReal_le_ofReal
    nlinarith [hx.1,hx.2]
  have hmuMass : mu univ≤ENNReal.ofReal (1+D.pickSupportRadius^2)*rho univ := by
    dsimp only [mu]
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    simpa only [lintegral_const] using lintegral_mono_ae hweight
  letI : IsFiniteMeasure mu := ⟨hmuMass.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  let alpha : ℝ := (D.finitePickLift I).re-∫t : ℝ, t/(1+t^2) ∂mu
  refine ⟨mu,alpha,beta,inferInstance,hbeta,hmunull,?_⟩
  intro z hz
  have hcast (t : ℝ) : (t:ℂ)/(1+(t:ℂ)^2)=((t/(1+t^2):ℝ):ℂ) := by push_cast;rfl
  have hcorrection : (∫t : ℝ, (t:ℂ)/(1+(t:ℂ)^2) ∂mu)=
      (((∫t : ℝ, t/(1+t^2) ∂mu):ℝ):ℂ) := by
    simp_rw [hcast]
    exact integral_complex_ofReal
  rw [hrep z hz,←Measure.integral_subtractedResolventKernel_withDensity rho hz.ne',
    integral_subtractedResolventKernel_eq hz.ne',hcorrection]
  simp only [alpha,Complex.ofReal_sub,mu]
  ring

#print axioms finitePickMeasure_support_subset
#print axioms exists_finitePickLift_resolvent_representation

end Cantor.InverseSpectral.Realization.FiniteGapData
