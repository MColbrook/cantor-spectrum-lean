module

public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.TraceIdentity
public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.L2Mass

/-! # The actual source kernel has the prescribed carrier modulus and mass

The original-set theorems construct both Cauchy densities, their genuine
two-sided traces, and the source branch traces. Actual Green-series
Fatou removes the reference and signed-node real logarithms. The
cross-multiplied identity then proves the density-ratio modulus. The
genuine direct Cauchy theorem has already removed the divisor measure's
singular part, so the resulting L2 boundary mass is exactly one.

This establishes boundary membership and normalization. It does not
assert character gluing or the reproducing/evaluation identity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_sourceCompactBranch_boundary_modulus_and_mass
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (theta : Divisors ℕ) :
    ∃nu : ProbabilityMeasure ℝ,∃w : ℝ→ℝ,∃fplus fminus : ℝ→ℂ,
      (nu : Measure ℝ) (compactSpectrum E)ᶜ=0 ∧
      (nu : Measure ℝ)=cauchyACPart (nu : Measure ℝ) ∧
      Measurable w ∧ Integrable w volume ∧ (∀t,0≤w t) ∧
      (∀t∉compactSpectrum E,w t=0) ∧
      volume.withDensity (fun t=>ENNReal.ofReal (w t))=compactCauchyMeasure mu ∧
      (∀ᵐt∂volume.restrict (compactSpectrum E),0<w t) ∧
      AEStronglyMeasurable fplus volume ∧ AEStronglyMeasurable fminus volume ∧
      (∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
        (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
          resolventTransform (compactCauchyMeasure mu) z) ∧
      (∀ᵐt : ℝ,∀aperture : ℝ,0<aperture →
        Tendsto (d.sourceCompactBranch hE hmin hU theta)
          (𝓝[upperNontangentialCone t aperture] (t : ℂ)) (𝓝 (fplus t)) ∧
        Tendsto (d.sourceCompactBranch hE hmin hU theta)
          (𝓝[lowerNontangentialCone t aperture] (t : ℂ)) (𝓝 (fminus t))) ∧
      (∀ᵐt∂volume.restrict (compactSpectrum E),
        ‖fplus t‖^2=cauchyRNDensity (nu : Measure ℝ) t/w t ∧
        ‖fminus t‖^2=cauchyRNDensity (nu : Measure ℝ) t/w t) ∧
      MemLp fplus 2 (compactCauchyMeasure mu) ∧ MemLp fminus 2 (compactCauchyMeasure mu) ∧
      (∫t,‖fplus t‖^2∂compactCauchyMeasure mu)=1 ∧
      (∫t,‖fminus t‖^2∂compactCauchyMeasure mu)=1 := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  obtain ⟨nu,hs,hprod,v,hvI,hv0,hvMass,hvTrace⟩ :=
    d.exists_actual_divisor_probability_integrable_traces hE hmin hU hmu hgap theta
  have heq : (nu : Measure ℝ)=cauchyACPart (nu : Measure ℝ) :=
    supported_reflectionless_probability_eq_cauchyACPart hE hmin hU
      d.densityConstant_pos d.density hmu nu hs hvTrace
  have hvertical : ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun y : ℝ=>(resolventTransform (nu : Measure ℝ) ((t : ℂ)+(y : ℂ)*I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi*v t)) := by
    filter_upwards [hvTrace] with t ht
    have hh := Complex.continuous_im.continuousAt.tendsto.comp
      ((ht.1 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one))
    simpa only [Function.comp_def,mul_im,mul_re,I_re,I_im,ofReal_re,ofReal_im,
      zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero] using hh
  have hRN : v=ᵐ[volume.restrict (compactSpectrum E)] cauchyRNDensity (nu : Measure ℝ) :=
    (integrable_boundary_density_and_mass_bound_of_cauchy_trace hvertical).1
  have hRNTrace : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t
        (I*(Real.pi*cauchyRNDensity (nu : Measure ℝ) t : ℂ)) ∧
      HasLowerNontangentialTrace (resolventTransform (nu : Measure ℝ)) t
        (-(I*(Real.pi*cauchyRNDensity (nu : Measure ℝ) t : ℂ))) := by
    filter_upwards [hvTrace,hRN] with t ht he
    simpa only [he] using ht
  obtain ⟨w,hwM,hwI,hw0,hwK,hwR,hwp,hwpos,hwTrace⟩ :=
    exists_actual_original_compact_cauchy_reflectionless hE hmin hU
      d.densityConstant_pos d.density mu hmu
  obtain ⟨fplus,fminus,hfplus,hfminus,hfTrace⟩ :=
    d.exists_actual_sourceCompactBranch_two_sided_trace hE hmin hU hgap hmu theta
  have hfTraceK : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fplus t) ∧
      HasLowerNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fminus t) := by
    filter_upwards [ae_restrict_of_ae hfTrace] with t ht
    exact ⟨fun a ha=>(ht a ha).1,fun a ha=>(ht a ha).2⟩
  have hmod := d.sourceCompactBranch_boundary_modulus_of_traces hE hmin hU hgap theta
    (nu : Measure ℝ) hprod hwpos (Eventually.of_forall (fun _=>ENNReal.toReal_nonneg))
    hwTrace hRNTrace hfTraceK
  have hK := (isClosed_compactSpectrum hE hmin).measurableSet
  have hsAE : ∀ᵐt∂(nu : Measure ℝ),t∈compactSpectrum E := ae_iff.mpr hs
  have hvRNK := cauchyRNDensity_zero_off_support (nu : Measure ℝ) hsAE
  have hLplus := memLp_two_and_integral_norm_sq_of_density_ratio hK hwM hw0 hwK hwR
    (integrable_cauchyRNDensity (nu : Measure ℝ)) hvRNK hwpos hfplus (hmod.mono (fun _ ht=>ht.1))
  have hLminus := memLp_two_and_integral_norm_sq_of_density_ratio hK hwM hw0 hwK hwR
    (integrable_cauchyRNDensity (nu : Measure ℝ)) hvRNK hwpos hfminus (hmod.mono (fun _ ht=>ht.2))
  refine ⟨nu,w,fplus,fminus,hs,heq,hwM,hwI,hw0,hwK,hwR,hwpos,hfplus,hfminus,
    hprod,hfTrace,hmod,hLplus.1,hLminus.1,?_,?_⟩
  · exact hLplus.2.trans (integral_cauchyRNDensity_eq_one nu heq)
  · exact hLminus.2.trans (integral_cauchyRNDensity_eq_one nu heq)

#print axioms exists_actual_sourceCompactBranch_boundary_modulus_and_mass

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
