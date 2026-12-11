module

public import Cantor.InverseSpectral.InfiniteAbel.ActualDivisorReflectionless
public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundaryMass

/-! # Actual integrable two-sided divisor boundary densities

Canonical measure Fatou identifies the actual imaginary trace with the
Radon--Nikodym density. Its mass is bounded by the genuine probability
mass. This proves an L1 two-sided boundary trace without asserting that
the divisor measure has no singular part.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem integrable_divisor_density_of_reflectionless_trace {K : Set ℝ}
    (nu : ProbabilityMeasure ℝ) {g : ℝ→ℂ}
    (htrace : ∀ᵐ(t : ℝ)∂volume.restrict K,(g t).re=0 ∧ 0≤(g t).im ∧
      HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (g t)) :
    ∃v : ℝ→ℝ,IntegrableOn v K ∧ (∀ᵐt∂volume.restrict K,0≤v t) ∧
      (∫t in K,v t)≤1 ∧
      ∀ᵐ(t : ℝ)∂volume.restrict K,
        HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (I*(Real.pi*v t : ℂ)) ∧
        HasLowerNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (-(I*(Real.pi*v t : ℂ))) := by
  let v : ℝ→ℝ := fun t=>(g t).im/Real.pi
  have hg (t : ℝ) (ht : (g t).re=0) : g t=I*(Real.pi*v t : ℂ) := by
    apply Complex.ext
    · simp [mul_re,mul_im,ht]
    · simp only [mul_im,mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,
        mul_one,one_mul,zero_add,add_zero,sub_zero]
      dsimp only [v]
      field_simp
  have hvertical : ∀ᵐ(t : ℝ)∂volume.restrict K,
      Tendsto (fun y : ℝ=>(resolventTransform (nu : Measure ℝ) ((t : ℂ)+(y : ℂ)*I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi*v t)) := by
    filter_upwards [htrace] with t ht
    have h := Complex.continuous_im.continuousAt.tendsto.comp
      ((ht.2.2 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one))
    simpa only [Function.comp_def,v,mul_div_cancel₀ _ Real.pi_ne_zero] using h
  have hm := integrable_boundary_density_and_mass_bound_of_cauchy_trace hvertical
  refine ⟨v,hm.2.2.1,hm.2.1,?_,?_⟩
  · simpa using hm.2.2.2.2
  · filter_upwards [htrace] with t ht
    have hup : HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (I*(Real.pi*v t : ℂ)) := by
      rw [←hg t ht.1]
      exact ht.2.2
    refine ⟨hup,?_⟩
    intro aperture ha
    have h := Complex.continuous_conj.continuousAt.tendsto.comp
      ((hup aperture ha).comp (conj_lowerCone_tendsto_upperCone t aperture))
    simpa only [Function.comp_def,(nu : Measure ℝ).resolventTransform_conj,
      Complex.conj_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul] using h

#print axioms integrable_divisor_density_of_reflectionless_trace

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_divisor_probability_integrable_traces {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta : Divisors ℕ) :
    ∃nu : ProbabilityMeasure ℝ,(nu : Measure ℝ) (compactSpectrum E)ᶜ=0 ∧
      (∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
        (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
          resolventTransform (compactCauchyMeasure mu) z) ∧
      ∃v : ℝ→ℝ,IntegrableOn v (compactSpectrum E) ∧
        (∀ᵐt∂volume.restrict (compactSpectrum E),0≤v t) ∧ (∫t in compactSpectrum E,v t)≤1 ∧
        ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
          HasUpperNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (I*(Real.pi*v t : ℂ)) ∧
          HasLowerNontangentialTrace (resolventTransform (nu : Measure ℝ)) t (-(I*(Real.pi*v t : ℂ))) := by
  obtain ⟨nu,hs,hprod,g,hgM,htrace⟩ := d.exists_actual_reflectionless_divisor_probability hE hmin hU hmu hgap theta
  exact ⟨nu,hs,hprod,integrable_divisor_density_of_reflectionless_trace nu htrace⟩

#print axioms exists_actual_divisor_probability_integrable_traces

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
