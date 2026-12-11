module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationBoundary.Symmetry

/-! # The genuine evaluation quotient has the claimed boundary pairing

The quotient is simplified only after the actual source trace has been
proved nonzero and the genuine density-ratio modulus is supplied. The
same chosen divisor probability is retained throughout.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ComplexConjugate

def evaluationPairingPlus (cTheta cPsi : ℂ) (w : ℝ→ℝ) (fTheta fPsi : ℝ→ℂ) (t : ℝ) : ℂ :=
  I*(Real.pi*w t:ℂ)*((fPsi t/cPsi-fTheta t/cTheta)*conj (fTheta t))

def evaluationPairingMinus (cTheta cPsi : ℂ) (w : ℝ→ℝ) (fTheta fPsi : ℝ→ℂ) (t : ℝ) : ℂ :=
  -(I*(Real.pi*w t:ℂ))*(conj (fPsi t/cPsi-fTheta t/cTheta)*fTheta t)

theorem evaluationPairingMinus_eq_conj (cTheta cPsi : ℂ) (w : ℝ→ℝ) (fTheta fPsi : ℝ→ℂ) (t : ℝ) :
    evaluationPairingMinus cTheta cPsi w fTheta fPsi t=
      conj (evaluationPairingPlus cTheta cPsi w fTheta fPsi t) := by
  simp only [evaluationPairingMinus,evaluationPairingPlus,map_mul,conj_I,conj_ofReal,conj_conj,neg_mul]

theorem evaluation_boundary_quotient_algebra {a b cTheta cPsi : ℂ}
    (ha : a≠0) (hcTheta : cTheta≠0) (hcPsi : cPsi≠0) {w v : ℝ}
    (hmod : v=w*‖a‖^2) :
    (b/(a*cPsi)-cTheta⁻¹)*(I*(Real.pi*v:ℂ))=
      I*(Real.pi*w:ℂ)*((b/cPsi-a/cTheta)*conj a) := by
  have hnorm : ((‖a‖^2:ℝ):ℂ)=a*conj a := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hv : (v:ℂ)=(w:ℂ)*(a*conj a) := by rw [hmod,ofReal_mul,hnorm]
  rw [hv]
  field_simp

#print axioms evaluationPairingMinus_eq_conj
#print axioms evaluation_boundary_quotient_algebra

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem actual_divisor_probability_rn_two_sided_trace
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (theta : Divisors ℕ) (nu : ProbabilityMeasure ℝ)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform (nu:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z) :
    ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (resolventTransform (nu:Measure ℝ)) t
        (I*(Real.pi*cauchyRNDensity (nu:Measure ℝ) t:ℂ)) ∧
      HasLowerNontangentialTrace (resolventTransform (nu:Measure ℝ)) t
        (-(I*(Real.pi*cauchyRNDensity (nu:Measure ℝ) t:ℂ))) := by
  obtain ⟨g,_,hg⟩ := d.actual_divisor_probability_upper_reflectionless hE hmin hU hmu theta nu hprod
  obtain ⟨v,hvI,hv0,hvMass,hvTrace⟩ := integrable_divisor_density_of_reflectionless_trace nu hg
  have hvVertical : ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun y : ℝ=>(resolventTransform (nu:Measure ℝ) ((t:ℂ)+(y:ℂ)*I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi*v t)) := by
    filter_upwards [hvTrace] with t ht
    have h := Complex.continuous_im.continuousAt.tendsto.comp
      ((ht.1 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one))
    simpa only [Function.comp_def,mul_im,mul_re,I_re,I_im,ofReal_re,ofReal_im,
      zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero] using h
  have heq : v=ᵐ[volume.restrict (compactSpectrum E)] cauchyRNDensity (nu:Measure ℝ) :=
    (integrable_boundary_density_and_mass_bound_of_cauchy_trace hvVertical).1
  filter_upwards [hvTrace,heq] with t ht he
  simpa only [he] using ht

theorem evaluationSource_pairing_traces_of_actual_witnesses
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (nu : ProbabilityMeasure ℝ)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform (nu:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    {w : ℝ→ℝ} {fTheta fPsi : ℝ→ℂ}
    (hw : ∀ᵐt∂volume.restrict (compactSpectrum E),0<w t)
    (hmod : ∀ᵐt∂volume.restrict (compactSpectrum E),
      ‖fTheta t‖^2=cauchyRNDensity (nu:Measure ℝ) t/w t)
    (hfTheta : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fTheta t))
    (hfPsi : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU psi) t (fPsi t))
    (hfNe : ∀ᵐt∂volume.restrict (compactSpectrum E),fTheta t≠0) :
    ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.evaluationSource hE hmin hU theta psi (nu:Measure ℝ)) t
        (evaluationPairingPlus (d.sourceKernelBranch hE hmin hU theta (-1))
          (d.sourceKernelBranch hE hmin hU psi (-1)) w fTheta fPsi t) ∧
      HasLowerNontangentialTrace (d.evaluationSource hE hmin hU theta psi (nu:Measure ℝ)) t
        (evaluationPairingMinus (d.sourceKernelBranch hE hmin hU theta (-1))
          (d.sourceKernelBranch hE hmin hU psi (-1)) w fTheta fPsi t) := by
  filter_upwards [hw,hmod,hfTheta,hfPsi,hfNe,
    d.actual_divisor_probability_rn_two_sided_trace hE hmin hU hmu theta nu hprod]
    with t htw htm htTheta htPsi htNe htNu
  have hcross : cauchyRNDensity (nu:Measure ℝ) t=w t*‖fTheta t‖^2 := by
    rw [mul_comm]
    exact ((eq_div_iff htw.ne').mp htm).symm
  have hup : HasUpperNontangentialTrace (d.evaluationSource hE hmin hU theta psi (nu:Measure ℝ)) t
      (evaluationPairingPlus (d.sourceKernelBranch hE hmin hU theta (-1))
        (d.sourceKernelBranch hE hmin hU psi (-1)) w fTheta fPsi t) := by
    intro aperture ha
    have hraw := (((htPsi aperture ha).div
      ((htTheta aperture ha).mul_const (d.sourceKernelBranch hE hmin hU psi (-1)))
      (mul_ne_zero htNe (d.sourceKernelBranch_ne_zero hE hmin hU psi (-1)))).sub_const
      (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹).mul (htNu.1 aperture ha)
    rw [evaluation_boundary_quotient_algebra htNe
      (d.sourceKernelBranch_ne_zero hE hmin hU theta (-1))
      (d.sourceKernelBranch_ne_zero hE hmin hU psi (-1)) hcross] at hraw
    exact hraw
  refine ⟨hup,?_⟩
  rw [evaluationPairingMinus_eq_conj]
  exact lower_nontangential_trace_of_conjugation
    (fun z hz => d.evaluationSource_conj_nonreal hE hmin hU hgap theta psi (nu:Measure ℝ) hz) hup

#print axioms actual_divisor_probability_rn_two_sided_trace
#print axioms evaluationSource_pairing_traces_of_actual_witnesses

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
