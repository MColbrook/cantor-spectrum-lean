module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.PoissonReproduction

/-! # Actual Poisson localization for the required finite-height cones

This adapts, with attribution, TauCeti's Nontangential/Bounds localization
proof to aperture four and height three. These strict cones contain the
paper-facing closed cones of aperture three and height at most two.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology ENNReal Real

theorem finite_height_far_poisson_kernel {x : ℝ} (hx : |x|≤1) {z : ℂ}
    (hz : z∈nontangentialCone 4 3 x) {s : ℝ} (hs : 32≤|s|) :
    upperHalfPlanePoissonKernel z s≤24/Real.pi*(1+s^2)⁻¹ := by
  obtain ⟨hy,hcone,hheight⟩ := mem_nontangentialCone.mp hz
  have hy3 : z.im<3 := by
    by_contra hn
    have hle : (3:ℝ≥0∞)≤ENNReal.ofReal z.im := by
      simpa using ENNReal.ofReal_le_ofReal (le_of_not_gt hn)
    exact hheight.not_ge hle
  have hre : |z.re|≤13 := by
    have ht := abs_sub_abs_le_abs_sub z.re x
    linarith
  have hsa : |s|/2≤|s-z.re| := by
    have ht := abs_sub_abs_le_abs_sub s z.re
    linarith
  have hsa2 : s^2≤4*(s-z.re)^2 := by
    nlinarith [sq_abs s,sq_abs (s-z.re),abs_nonneg s,abs_nonneg (s-z.re)]
  have hs2 : 1≤s^2 := by nlinarith [sq_abs s]
  have hn : normSq ((s:ℂ)-z)=(s-z.re)^2+z.im^2 := by
    simp only [normSq_apply,sub_re,ofReal_re,sub_im,ofReal_im,zero_sub]
    ring
  rw [upperHalfPlanePoissonKernel_eq,hn]
  have hd : 0<(s-z.re)^2+z.im^2 := by positivity
  apply (div_le_iff₀ (mul_pos Real.pi_pos hd)).mpr
  have heq : (24/Real.pi*(1+s^2)⁻¹)*(Real.pi*((s-z.re)^2+z.im^2))=
      24*((s-z.re)^2+z.im^2)/(1+s^2) := by
    field_simp
  rw [heq,le_div_iff₀ (by positivity : 0<1+s^2)]
  have hmul := mul_nonneg (show 0≤3-z.im by linarith) (show 0≤1+s^2 by positivity)
  nlinarith [sq_nonneg z.im]

theorem finite_height_poisson_localization {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] {g : ℝ→F} (hg : AEMeasurable (fun s => ‖g s‖ₑ))
    {x : ℝ} (hx : |x|≤1) {z : ℂ} (hz : z∈nontangentialCone 4 3 x) :
    upperHalfPlanePoissonLIntegral (volume.withDensity (fun s => ‖g s‖ₑ)) z≤
      33*maximalFunction volume ((Icc (-32:ℝ) 32).indicator g) x+
        ENNReal.ofReal (24/Real.pi)*(∫⁻s,‖g s‖ₑ∂upperHalfPlanePoissonMeasure) := by
  let S : Set ℝ := Icc (-32) 32
  let k : ℝ→ℝ≥0∞ := fun s => ENNReal.ofReal (upperHalfPlanePoissonKernel z s)
  have hk : Measurable k := (measurable_upperHalfPlanePoissonKernel z).ennreal_ofReal
  rw [upperHalfPlanePoissonLIntegral_def,←lintegral_add_compl _ (measurableSet_Icc:MeasurableSet S)]
  gcongr
  · rw [restrict_withDensity measurableSet_Icc,←withDensity_indicator measurableSet_Icc,
      ←upperHalfPlanePoissonLIntegral_def]
    have hind : (S.indicator (fun s => ‖g s‖ₑ))=(fun s => ‖S.indicator g s‖ₑ) := by
      funext s
      exact (eNorm_indicator_eq_indicator_eNorm g s).symm
    rw [hind]
    have h1 := le_nontangentialMaximalFunction
      (u:=upperHalfPlanePoissonLIntegral (volume.withDensity (fun s => ‖S.indicator g s‖ₑ))) hz
    have h2 := nontangentialMaximalFunction_upperHalfPlanePoissonLIntegral_le 4 3 (S.indicator g) x
    have h1' : upperHalfPlanePoissonLIntegral
        (volume.withDensity (fun s => ‖S.indicator g s‖ₑ)) z≤
        nontangentialMaximalFunction 4 3
          (upperHalfPlanePoissonLIntegral (volume.withDensity (fun s => ‖S.indicator g s‖ₑ))) x := by
      simpa using h1
    apply h1'.trans
    norm_num at h2 ⊢
    exact h2
  · rw [restrict_withDensity measurableSet_Icc.compl,←withDensity_indicator measurableSet_Icc.compl,
      lintegral_withDensity_eq_lintegral_mul₀ (hg.indicator measurableSet_Icc.compl) hk.aemeasurable]
    apply lintegral_indicator_compl_mul_upperHalfPlanePoissonKernel_le hg
    intro s hs
    have hs' : 32≤|s| := by
      simp only [S,mem_Icc,not_and_or,not_le] at hs
      rcases hs with hs|hs
      · rw [abs_of_neg (by linarith)];linarith
      · rw [abs_of_pos (by linarith)];linarith
    exact finite_height_far_poisson_kernel hx hz hs'

theorem finite_height_poisson_max_localization {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] {g : ℝ→F} (hg : AEMeasurable (fun s => ‖g s‖ₑ))
    {x : ℝ} (hx : |x|≤1) :
    nontangentialMaximalFunction 4 3
      (upperHalfPlanePoissonLIntegral (volume.withDensity (fun s => ‖g s‖ₑ))) x≤
      33*maximalFunction volume ((Icc (-32:ℝ) 32).indicator g) x+
        ENNReal.ofReal (24/Real.pi)*(∫⁻s,‖g s‖ₑ∂upperHalfPlanePoissonMeasure) :=
  nontangentialMaximalFunction_le_iff.mpr (fun z hz => by
    simpa using finite_height_poisson_localization hg hx hz)

#print axioms finite_height_far_poisson_kernel
#print axioms finite_height_poisson_localization
#print axioms finite_height_poisson_max_localization

end Cantor.InverseSpectral.DirectCauchy
