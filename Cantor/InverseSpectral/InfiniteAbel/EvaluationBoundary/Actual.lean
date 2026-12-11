module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationBoundary.Pairing

/-! # Constructed evaluation-boundary witnesses for both actual divisors

The theta modulus theorem is called once, preserving its actual divisor
probability, density, and kernel trace. The psi theorem contributes its
genuine trace and L2 class for the same harmonic measure; its auxiliary
density is not substituted for the retained theta density. Every field
below is constructed from the original hypotheses.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators ComplexConjugate

structure EvaluationBoundaryData {E : Set ℝ} (d : OriginalCorrectedData E)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (mu : Measure (compactSpectrum E)) (theta psi : Divisors ℕ) where
  nu : ProbabilityMeasure ℝ
  w : ℝ→ℝ
  fTheta : ℝ→ℂ
  fPsi : ℝ→ℂ
  support : (nu:Measure ℝ) (compactSpectrum E)ᶜ=0
  absolutelyContinuousPart : (nu:Measure ℝ)=cauchyACPart (nu:Measure ℝ)
  w_measurable : Measurable w
  w_integrable : Integrable w volume
  w_nonneg : ∀t,0≤w t
  w_zero_off : ∀t∉compactSpectrum E,w t=0
  density : volume.withDensity (fun t=>ENNReal.ofReal (w t))=compactCauchyMeasure mu
  w_positive : ∀ᵐt∂volume.restrict (compactSpectrum E),0<w t
  theta_measurable : AEStronglyMeasurable fTheta volume
  psi_measurable : AEStronglyMeasurable fPsi volume
  product : ∀z : ℂ,z.im≠0 → resolventTransform (nu:Measure ℝ) z=
    (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
      resolventTransform (compactCauchyMeasure mu) z
  theta_trace : ∀ᵐt∂volume.restrict (compactSpectrum E),
    HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fTheta t)
  psi_trace : ∀ᵐt∂volume.restrict (compactSpectrum E),
    HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU psi) t (fPsi t)
  theta_nonzero : ∀ᵐt∂volume.restrict (compactSpectrum E),fTheta t≠0
  theta_modulus : ∀ᵐt∂volume.restrict (compactSpectrum E),
    ‖fTheta t‖^2=cauchyRNDensity (nu:Measure ℝ) t/w t
  theta_L2 : MemLp fTheta 2 (compactCauchyMeasure mu)
  psi_L2 : MemLp fPsi 2 (compactCauchyMeasure mu)
  theta_norm_one : (∫t,‖fTheta t‖^2∂compactCauchyMeasure mu)=1
  psi_norm_one : (∫t,‖fPsi t‖^2∂compactCauchyMeasure mu)=1
  plus_integrable : IntegrableOn
    (evaluationPairingPlus (d.sourceKernelBranch hE hmin hU theta (-1))
      (d.sourceKernelBranch hE hmin hU psi (-1)) w fTheta fPsi) (compactSpectrum E)
  minus_integrable : IntegrableOn
    (evaluationPairingMinus (d.sourceKernelBranch hE hmin hU theta (-1))
      (d.sourceKernelBranch hE hmin hU psi (-1)) w fTheta fPsi) (compactSpectrum E)
  source_traces : ∀ᵐt∂volume.restrict (compactSpectrum E),
    HasUpperNontangentialTrace (d.evaluationSource hE hmin hU theta psi (nu:Measure ℝ)) t
      (evaluationPairingPlus (d.sourceKernelBranch hE hmin hU theta (-1))
        (d.sourceKernelBranch hE hmin hU psi (-1)) w fTheta fPsi t) ∧
    HasLowerNontangentialTrace (d.evaluationSource hE hmin hU theta psi (nu:Measure ℝ)) t
      (evaluationPairingMinus (d.sourceKernelBranch hE hmin hU theta (-1))
        (d.sourceKernelBranch hE hmin hU psi (-1)) w fTheta fPsi t)

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_evaluation_boundary_data
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ) :
    Nonempty (EvaluationBoundaryData d hE hmin hU mu theta psi) := by
  obtain ⟨nu,w,fTheta,fThetaMinus,hs,heq,hwM,hwI,hw0,hwK,hwR,hwpos,hfTM,hfTMinusM,
    hprod,hfTTrace,hmod,hfTLp,hfTMinusLp,hfTMass,hfTMinusMass⟩ :=
      d.exists_actual_sourceCompactBranch_boundary_modulus_and_mass hE hmin hU hgap hmu theta
  obtain ⟨nuPsi,wPsi,fPsi,fPsiMinus,hsPsi,heqPsi,hwPM,hwPI,hwP0,hwPK,hwPR,hwPpos,hfPM,hfPMinusM,
    hpProd,hfPTrace,hpMod,hfPLp,hfPMinusLp,hfPMass,hfPMinusMass⟩ :=
      d.exists_actual_sourceCompactBranch_boundary_modulus_and_mass hE hmin hU hgap hmu psi
  have ht : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fTheta t) := by
    filter_upwards [ae_restrict_of_ae hfTTrace] with t ht
    exact fun aperture ha=>(ht aperture ha).1
  have hp : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU psi) t (fPsi t) := by
    filter_upwards [ae_restrict_of_ae hfPTrace] with t ht
    exact fun aperture ha=>(ht aperture ha).1
  have hn := (d.actual_sourceCompactBranch_trace_ne_zero hE hmin hU hmu theta nu hprod hwpos hmod).mono
    (fun _ ht=>ht.1)
  have htrace := d.evaluationSource_pairing_traces_of_actual_witnesses hE hmin hU hmu hgap
    theta psi nu hprod hwpos (hmod.mono (fun _ ht=>ht.1)) ht hp hn
  obtain ⟨hiPlus,hiMinus⟩ := evaluation_pairing_integrable hwM hw0 hwR
    (d.sourceKernelBranch hE hmin hU theta (-1)) (d.sourceKernelBranch hE hmin hU psi (-1)) hfTLp hfPLp
  exact ⟨{
    nu := nu
    w := w
    fTheta := fTheta
    fPsi := fPsi
    support := hs
    absolutelyContinuousPart := heq
    w_measurable := hwM
    w_integrable := hwI
    w_nonneg := hw0
    w_zero_off := hwK
    density := hwR
    w_positive := hwpos
    theta_measurable := hfTM
    psi_measurable := hfPM
    product := hprod
    theta_trace := ht
    psi_trace := hp
    theta_nonzero := hn
    theta_modulus := hmod.mono (fun _ ht=>ht.1)
    theta_L2 := hfTLp
    psi_L2 := hfPLp
    theta_norm_one := hfTMass
    psi_norm_one := hfPMass
    plus_integrable := hiPlus.integrableOn
    minus_integrable := hiMinus.integrableOn
    source_traces := htrace }⟩

theorem EvaluationBoundaryData.jump_integral {mu : Measure (compactSpectrum E)} {theta psi : Divisors ℕ}
    (b : EvaluationBoundaryData d hE hmin hU mu theta psi) :
    (∫t in compactSpectrum E,
      evaluationPairingPlus (d.sourceKernelBranch hE hmin hU theta (-1))
        (d.sourceKernelBranch hE hmin hU psi (-1)) b.w b.fTheta b.fPsi t-
      evaluationPairingMinus (d.sourceKernelBranch hE hmin hU theta (-1))
        (d.sourceKernelBranch hE hmin hU psi (-1)) b.w b.fTheta b.fPsi t)=
      I*((2*Real.pi:ℝ):ℂ)*
        (((∫t,(b.fPsi t/d.sourceKernelBranch hE hmin hU psi (-1)-
          b.fTheta t/d.sourceKernelBranch hE hmin hU theta (-1))*conj (b.fTheta t)∂compactCauchyMeasure mu).re):ℂ) :=
  integral_evaluation_pairing_jump b.w_measurable b.w_nonneg b.w_zero_off b.density
    (d.sourceKernelBranch hE hmin hU theta (-1)) (d.sourceKernelBranch hE hmin hU psi (-1)) b.theta_L2 b.psi_L2

#print axioms exists_actual_evaluation_boundary_data
#print axioms EvaluationBoundaryData.jump_integral

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
