module

public import Cantor.InverseSpectral.InfiniteAbel.CauchyDensityPart
public import Cantor.InverseSpectral.InfiniteAbel.PureImaginaryCauchyIntegral
public import Cantor.InverseSpectral.InfiniteAbel.DivisorBoundaryMass
public import Cantor.InverseSpectral.DirectCauchy.OriginalDirectCauchy
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.ActualOriginal
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.Analyticity
public import Cantor.InverseSpectral.DirectCauchy.PowerMajorantDifference
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.CauchyInfinity
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-! # Genuine direct Cauchy excludes the divisor probability's singular part

The actual supported probability transform is compared with the actual
harmonic probability transform. Equal masses give its full planar
infinity normalization. The original-set global power-majorant theorem,
actual holomorphy and the proved L1 nontangential traces discharge every
literal DCT class condition. Its Cauchy identity identifies the measure
with its actual Radon--Nikodym density, using canonical Stieltjes
inversion. No absolute continuity or reproducing identity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem supported_reflectionless_probability_eq_cauchyACPart {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (nu : ProbabilityMeasure ℝ) (hs : (nu : Measure ℝ) (compactSpectrum E)ᶜ=0)
    {v : ℝ→ℝ}
    (ht : ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (I*(Real.pi*v t : ℂ)) ∧
      HasLowerNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (-(I*(Real.pi*v t : ℂ)))) :
    (nu : Measure ℝ)=cauchyACPart (nu : Measure ℝ) := by
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsProbabilityMeasure (compactCauchyMeasure mu) := ⟨by rw [compactCauchyMeasure_univ];simp⟩
  have hK := isClosed_compactSpectrum hE hmin
  have hsigma : compactCauchyMeasure mu (compactSpectrum E)ᶜ=0 := by
    rw [compactCauchyMeasure,Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
    have heq : Subtype.val ⁻¹' (compactSpectrum E)ᶜ=(∅ : Set (compactSpectrum E)) := by
      ext t
      simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false]
      exact not_not.mpr t.property
    rw [heq,measure_empty]
  have hsAE : ∀ᵐt∂(nu : Measure ℝ),t∈compactSpectrum E := ae_iff.mpr hs
  have hsigmaAE : ∀ᵐt∂compactCauchyMeasure mu,t∈compactSpectrum E := ae_iff.mpr hsigma
  obtain ⟨w,hwM,hwI,hw0,hwK,hwR,hwp,hwpos,hwtrace⟩ :=
    exists_actual_original_compact_cauchy_reflectionless hE hmin hU hk hden mu hmu
  have hvertical : ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun y : ℝ=>(resolventTransform (nu : Measure ℝ) ((t : ℂ)+(y : ℂ)*I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi*v t)) := by
    filter_upwards [ht] with t ht
    have hh := Complex.continuous_im.continuousAt.tendsto.comp
      ((ht.1 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one))
    simpa only [Function.comp_def,mul_im,mul_re,I_re,I_im,ofReal_re,ofReal_im,
      zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero] using hh
  have hRN : v=ᵐ[volume.restrict (compactSpectrum E)] cauchyRNDensity (nu : Measure ℝ) :=
    (integrable_boundary_density_and_mass_bound_of_cauchy_trace hvertical).1
  let f : ℝ→ℝ := fun t=>cauchyRNDensity (nu : Measure ℝ) t-w t
  let plus : ℝ→ℂ := fun t=>I*(Real.pi*f t : ℂ)
  let minus : ℝ→ℂ := fun t=> -(I*(Real.pi*f t : ℂ))
  let F : ℂ→ℂ := fun z=>resolventTransform (nu : Measure ℝ) z-resolventTransform (compactCauchyMeasure mu) z
  have hfi : Integrable f volume := (integrable_cauchyRNDensity (nu : Measure ℝ)).sub hwI
  have hpi : IntegrableOn plus (compactSpectrum E) := by
    convert! ((hfi.ofReal.const_mul (Real.pi : ℂ)).const_mul I).integrableOn using 1
  have hmi : IntegrableOn minus (compactSpectrum E) := hpi.neg
  have hp : ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),HasUpperNontangentialTrace F t (plus t) := by
    filter_upwards [ht,hwtrace,hRN] with t hnu hbase hRN
    intro aperture ha
    have h := (hnu.1 aperture ha).sub (hbase.1 aperture ha)
    convert! h using 1
    dsimp only [plus,f]
    rw [hRN]
    push_cast
    ring
  have hm : ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),HasLowerNontangentialTrace F t (minus t) := by
    filter_upwards [ht,hwtrace,hRN] with t hnu hbase hRN
    intro aperture ha
    have h := (hnu.2 aperture ha).sub (hbase.2 aperture ha)
    convert! h using 1
    dsimp only [minus,f]
    rw [hRN]
    push_cast
    ring
  have hhol : DifferentiableOn ℂ F (realCarrier (compactSpectrum E))ᶜ :=
    (differentiableOn_cauchy_of_closed_carrier_support hK (nu : Measure ℝ) hs).sub
      (differentiableOn_cauchy_of_closed_carrier_support hK (compactCauchyMeasure mu) hsigma)
  have hinfty : Tendsto (fun z : ℂ=>z*F z) (cobounded ℂ) (𝓝 0) :=
    tendsto_mul_sub_cauchy_transforms_cobounded (compactSpectrum_subset_unit_interval hmin)
      (nu : Measure ℝ) (compactCauchyMeasure mu) hsAE hsigmaAE (by simp)
  have hpower : HasPowerHarmonicMajorant (compactSpectrum E) F :=
    (actual_original_finite_measure_cauchy_power_majorant hE hmin hU hk hden (nu : Measure ℝ) hs).sub
      (actual_original_finite_measure_cauchy_power_majorant hE hmin hU hk hden (compactCauchyMeasure mu) hsigma)
  have hclass : NontangentialDenjoyHardyDifferential (compactSpectrum E) F :=
    ⟨hhol,hinfty,hpower,plus,minus,hpi,hmi,hp,hm⟩
  have hDCT := actual_original_nontangential_cauchy_formula hE hmin hU hk hden hclass hpi hmi hp hm
  apply Measure.ext_of_resolventTransform
  intro z hz
  have hzΩ : z∈(realCarrier (compactSpectrum E))ᶜ := fun h=>hz.ne' h.1
  have heq := hDCT hzΩ
  dsimp only [plus,minus,f] at heq
  simp only [ofReal_sub] at heq
  rw [boundaryCauchyIntegral_density_difference hK.measurableSet
      (integrable_cauchyRNDensity (nu : Measure ℝ)) hwI
      (cauchyRNDensity_zero_off_support (nu : Measure ℝ) hsAE) (Eventually.of_forall hwK) hz.ne',
    ←resolventTransform_cauchyACPart (nu : Measure ℝ) z,
    ←CauchyTransform.resolventTransform_eq_densityCauchyIntegral hwI (Eventually.of_forall hw0) hwR z] at heq
  dsimp only [F] at heq
  exact sub_left_injective heq

#print axioms supported_reflectionless_probability_eq_cauchyACPart

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_absolutelyContinuous_divisor_probability {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta : Divisors ℕ) :
    ∃nu : ProbabilityMeasure ℝ,(nu : Measure ℝ) (compactSpectrum E)ᶜ=0 ∧
      (∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
        (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
          resolventTransform (compactCauchyMeasure mu) z) ∧
      (nu : Measure ℝ)=cauchyACPart (nu : Measure ℝ) ∧ (nu : Measure ℝ)≪volume := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  obtain ⟨nu,hs,hprod,v,hvi,hv0,hvMass,htrace⟩ :=
    d.exists_actual_divisor_probability_integrable_traces hE hmin hU hmu hgap theta
  have heq := supported_reflectionless_probability_eq_cauchyACPart hE hmin hU
    d.densityConstant_pos d.density hmu nu hs htrace
  refine ⟨nu,hs,hprod,heq,?_⟩
  rw [heq]
  exact withDensity_absolutelyContinuous _ _

#print axioms exists_actual_absolutelyContinuous_divisor_probability

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
