module

public import Cantor.InverseSpectral.Comb.LocalNevanlinnaSupport
public import Cantor.InverseSpectral.Comb.PickLinearCoefficient
public import TauCeti.Analysis.Complex.Pick.Herglotz.Finite

/-! # Constructed compact Stieltjes representation from genuine exterior limits

The canonical finite Nevanlinna measure is proved supported in `[0,X]`
using actual local boundary limits. Weighting it by `1+t²` gives a
genuinely finite unsubtracted resolvent measure. The actual quotient-one
normalization fixes its linear coefficient to one. This generalizes the
project's finite spectral measure construction to transitions which
have two inverse boundary branches at retained slits.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Bornology Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology ENNReal

theorem nevanlinna_linear_eq_one_of_normalization {F : ℂ → ℂ}
    {rho : Measure ℝ} [IsFiniteMeasure rho] {beta alpha : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,
      F z = (beta:ℂ)*z+∫t,nevanlinnaKernel z t ∂rho+(alpha:ℂ))
    (hnorm : Tendsto (fun z => F z/z)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) : beta = 1 := by
  have hlim := tendsto_nevanlinna_normalized_imaginary hrep
  have hray := hnorm.comp tendsto_pickIntegerRay
  have hone : Tendsto (fun n : ℕ => (F (pickIntegerRay n)).im/((n:ℝ)+1)) atTop (𝓝 1) := by
    have hre := (Complex.continuous_re.tendsto (1:ℂ)).comp hray
    apply hre.congr
    intro n
    have hn : 0 < (n:ℝ)+1 := by positivity
    simp [pickIntegerRay,Complex.div_re,Complex.normSq_apply]
    field_simp [hn.ne'] <;> ring
  exact tendsto_nhds_unique hlim hone

theorem exists_compact_stieltjes_of_exterior_limits {F : ℂ → ℂ} {B : ℝ → ℝ} {X : ℝ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hPick : ∀z∈upperHalfPlaneSet,0 ≤ (F z).im)
    (hnorm : Tendsto (fun z => F z/z)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))
    (hlim : ∀x : ℝ,x < 0 ∨ X < x →
      Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ))) :
    ∃ (mu : Measure ℝ) (alpha : ℝ),IsFiniteMeasure mu ∧
      mu (Icc (0:ℝ) X)ᶜ = 0 ∧
      ∀z∈upperHalfPlaneSet,F z = (alpha:ℂ)+z+resolventTransform mu z := by
  obtain ⟨rho,beta,hrho,_,hrep⟩ :=
    exists_isFiniteMeasure_eq_nevanlinnaKernel_add hFd hPick
  letI : IsFiniteMeasure rho := hrho
  have hb : beta = 1 := nevanlinna_linear_eq_one_of_normalization hrep hnorm
  have hs := nevanlinna_support_of_real_exterior_limits hFd hrep hlim
  have hnull : rho (Icc (0:ℝ) X)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hs) rho.measure_compl_support
  let mu := rho.withDensity (fun t : ℝ => ENNReal.ofReal (1+t^2))
  have hmunull : mu (Icc (0:ℝ) X)ᶜ = 0 :=
    (withDensity_absolutelyContinuous _ _) hnull
  have hmem : ∀ᵐt ∂rho,t ∈ Icc (0:ℝ) X := ae_iff.mpr hnull
  have hweight : ∀ᵐt ∂rho,ENNReal.ofReal (1+t^2) ≤ ENNReal.ofReal (1+X^2) := by
    filter_upwards [hmem] with t ht
    have hpow := pow_le_pow_left₀ ht.1 ht.2 2
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmass : mu univ ≤ ENNReal.ofReal (1+X^2)*rho univ := by
    dsimp only [mu]
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    simpa only [lintegral_const] using lintegral_mono_ae hweight
  letI : IsFiniteMeasure mu :=
    ⟨hmass.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  let alpha : ℝ := (F I).re-∫t : ℝ,t/(1+t^2) ∂mu
  refine ⟨mu,alpha,inferInstance,hmunull,?_⟩
  intro z hz
  have hcast (t : ℝ) : (t:ℂ)/(1+(t:ℂ)^2) = ((t/(1+t^2):ℝ):ℂ) := by push_cast;rfl
  have hcorrection : (∫t : ℝ,(t:ℂ)/(1+(t:ℂ)^2) ∂mu) =
      (((∫t : ℝ,t/(1+t^2) ∂mu):ℝ):ℂ) := by
    simp_rw [hcast]
    exact integral_complex_ofReal
  rw [hrep z hz,← Measure.integral_subtractedResolventKernel_withDensity rho hz.ne',
    integral_subtractedResolventKernel_eq hz.ne',hcorrection]
  simp only [alpha,hb,Complex.ofReal_one,one_mul,Complex.ofReal_sub,mu]
  ring

#print axioms nevanlinna_linear_eq_one_of_normalization
#print axioms exists_compact_stieltjes_of_exterior_limits

end Cantor.InverseSpectral.Comb
