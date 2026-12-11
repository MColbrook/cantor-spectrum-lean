module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.FixedWeakBound
public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.MaximalFatou
public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.CauchyTranslateMass

/-! # The genuine finite Cauchy root majorant has a local half-power cone moment

The actual positive translates have uniformly bounded Poisson boundary
mass. Their derived weak-one estimates give uniform half-power moments.
Pointwise continuity in the open half-plane and Fatou's lemma pass that
bound to the actual unshifted majorant, including singular measures.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology ENNReal

theorem cone_half_moment_of_uniform_poisson_data
    {U : ℕ→ℂ→ℝ} {u : ℂ→ℝ} {f : ℕ→ℝ→ℝ} {B : ℝ≥0∞} (hB : B<∞)
    (hf : ∀n,AEMeasurable (fun t => ‖f n t‖ₑ) volume)
    (hN : ∀n,(∫⁻t,‖f n t‖ₑ∂upperHalfPlanePoissonMeasure)≤B)
    (h0 : ∀n,∀z∈upperHalfPlaneSet,0≤U n z)
    (hrep : ∀n,∀z∈upperHalfPlaneSet,ENNReal.ofReal (U n z)≤
      upperHalfPlanePoissonLIntegral (volume.withDensity (fun t => ‖f n t‖ₑ)) z)
    (hconv : ∀z∈upperHalfPlaneSet,Tendsto (fun n => U n z) atTop (𝓝 (u z))) :
    (∫⁻t in Icc (-1:ℝ) 1,(nontangentialMaximalFunction 4 3 u t)^(1/2:ℝ))<∞ := by
  obtain ⟨C,hC,hweak⟩ := exists_finite_height_local_weak_poisson_bound (F:=ℝ)
  let m : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
  letI : IsFiniteMeasure m := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  have hmax (n : ℕ) (t : ℝ) : nontangentialMaximalFunction 4 3 (U n) t≤
      nontangentialMaximalFunction 4 3
        (upperHalfPlanePoissonLIntegral (volume.withDensity (fun t => ‖f n t‖ₑ))) t := by
    apply nontangentialMaximalFunction_le_iff.mpr
    intro z hz
    have hzH : z∈upperHalfPlaneSet := (mem_nontangentialCone.mp hz).1
    rw [Real.eNorm_of_nonneg (h0 n z hzH)]
    have hPL : upperHalfPlanePoissonLIntegral (volume.withDensity (fun t => ‖f n t‖ₑ)) z≤
        nontangentialMaximalFunction 4 3
          (upperHalfPlanePoissonLIntegral (volume.withDensity (fun t => ‖f n t‖ₑ))) t := by
      simpa using (le_nontangentialMaximalFunction
        (u:=upperHalfPlanePoissonLIntegral (volume.withDensity (fun t => ‖f n t‖ₑ))) hz)
    exact (hrep n z hzH).trans hPL
  have hweak' (n : ℕ) (s : ℝ≥0∞) :
      s*m {t|s<nontangentialMaximalFunction 4 3 (U n) t}≤C*B := by
    have hmeas : MeasurableSet {t : ℝ|s<nontangentialMaximalFunction 4 3 (U n) t} :=
      measurableSet_lt measurable_const (measurable_actual_nontangential_maximum 4 3 (U n))
    rw [Measure.restrict_apply hmeas]
    have hsub : {t : ℝ|s<nontangentialMaximalFunction 4 3 (U n) t}∩Icc (-1:ℝ) 1⊆
        {t∈Icc (-1:ℝ) 1|s<nontangentialMaximalFunction 4 3
          (upperHalfPlanePoissonLIntegral (volume.withDensity (fun t => ‖f n t‖ₑ))) t} := by
      intro t ht
      exact ⟨ht.2,ht.1.trans_le (hmax n t)⟩
    exact (mul_le_mul le_rfl (measure_mono hsub) zero_le zero_le).trans
      ((hweak (f n) (hf n) s).trans (mul_le_mul le_rfl (hN n) zero_le zero_le))
  have hbound (n : ℕ) :
      (∫⁻t,(nontangentialMaximalFunction 4 3 (U n) t)^(1/2:ℝ)∂m)≤m univ+C*B :=
    lintegral_half_rpow_le_of_weak_one m
      (measurable_actual_nontangential_maximum 4 3 (U n)).aemeasurable (hweak' n)
  exact (lintegral_nontangential_rpow_le_of_pointwise_convergent m hconv (by norm_num) hbound).trans_lt
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top m univ,ENNReal.mul_lt_top hC hB⟩)

theorem finite_cauchy_root_half_cone_moment (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hnu : nu≠0) :
    (∫⁻t in Icc (-1:ℝ) 1,
      (nontangentialMaximalFunction 4 3 (cauchyRootMajorant nu) t)^(1/2:ℝ))<∞ := by
  obtain ⟨epsilon,hanti,hpos,hlim⟩ : ∃epsilon : ℕ→ℝ,StrictAnti epsilon ∧
      (∀n,0<epsilon n) ∧ Tendsto epsilon atTop (𝓝 0) := exists_seq_strictAnti_tendsto (0:ℝ)
  apply cone_half_moment_of_uniform_poisson_data
    (U:=fun n => cauchyRootTranslate nu (epsilon n))
    (f:=fun n => cauchyTranslateBoundary nu (epsilon n))
    (B:=ENNReal.ofReal (2*Real.pi*Real.sqrt (nu.real univ))) ENNReal.ofReal_lt_top
  · intro n
    exact (actual_cauchy_translate_boundary_integrable nu hnu (hpos n)).1.enorm.measurable.aemeasurable
  · intro n
    exact actual_cauchy_translate_weighted_mass_le nu hnu (hpos n)
  · intro n z hz
    exact (actual_cauchy_root_translate_data nu hnu (hpos n)).2.2.1 z hz.le
  · intro n z hz
    exact (actual_cauchy_translate_extended_poisson nu hnu (hpos n) hz).le
  · intro z hz
    have hU : HarmonicOnNhd (cauchyRootMajorant nu) upperHalfPlaneSet :=
      CauchyTransform.harmonicOnNhd_pickRootMajorant
        (CauchyTransform.differentiableOn_finite_measure_cauchy nu)
        (fun z hz => Cantor.InverseSpectral.InfiniteAbel.im_resolventTransform_pos_of_upper hnu hz)
    have ht : Tendsto (fun n => z+(epsilon n:ℂ)*I) atTop (𝓝 z) := by
      simpa only [ofReal_zero,zero_mul,add_zero] using!
        tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).mul_const I)
    exact (hU z hz).1.continuousAt.tendsto.comp ht

#print axioms cone_half_moment_of_uniform_poisson_data
#print axioms finite_cauchy_root_half_cone_moment

end Cantor.InverseSpectral.DirectCauchy
