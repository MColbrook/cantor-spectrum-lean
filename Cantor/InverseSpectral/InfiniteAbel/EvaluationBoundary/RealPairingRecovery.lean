module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationBoundary.Actual
public import Cantor.InverseSpectral.InfiniteAbel.EvaluationDirectCauchy
public import Cantor.InverseSpectral.InfiniteAbel.NormalizedL2Equality

/-! # Exact two-witness coherence and actual real pairings

Independently constructed trace representatives are identified by their
literal vertical limits before changing measure. The actual density and
support then transfer equality to the harmonic measure. Genuine direct
Cauchy and the proved jump integral discharge both real pairings.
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

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {mu : Measure (compactSpectrum E)} {theta psi : Divisors ℕ}

theorem EvaluationBoundaryData.trace_coherence_volume
    (b : EvaluationBoundaryData d hE hmin hU mu theta psi)
    (c : EvaluationBoundaryData d hE hmin hU mu psi theta) :
    (b.fPsi=ᵐ[volume.restrict (compactSpectrum E)] c.fTheta) ∧
      (b.fTheta=ᵐ[volume.restrict (compactSpectrum E)] c.fPsi) := by
  constructor
  · filter_upwards [b.psi_trace,c.theta_trace] with t hb hc
    exact tendsto_nhds_unique
      ((hb 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one))
      ((hc 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one))
  · filter_upwards [b.theta_trace,c.psi_trace] with t hb hc
    exact tendsto_nhds_unique
      ((hb 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one))
      ((hc 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one))

theorem EvaluationBoundaryData.trace_coherence_harmonic
    (b : EvaluationBoundaryData d hE hmin hU mu theta psi)
    (c : EvaluationBoundaryData d hE hmin hU mu psi theta) :
    (b.fPsi=ᵐ[compactCauchyMeasure mu] c.fTheta) ∧
      (b.fTheta=ᵐ[compactCauchyMeasure mu] c.fPsi) := by
  have hK := (isClosed_compactSpectrum hE hmin).measurableSet
  have hs : compactCauchyMeasure mu (compactSpectrum E)ᶜ=0 := by
    rw [compactCauchyMeasure,Measure.map_apply measurable_subtype_coe hK.compl]
    have he : (Subtype.val : compactSpectrum E→ℝ) ⁻¹' (compactSpectrum E)ᶜ=∅ := by
      ext t
      simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false]
      exact not_not_intro t.property
    rw [he,measure_empty]
  have hm : ∀ᵐt∂compactCauchyMeasure mu,t∈compactSpectrum E := ae_iff.mpr hs
  have hac : compactCauchyMeasure mu≪volume := by
    rw [←b.density]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨hPsi,hTheta⟩ := EvaluationBoundaryData.trace_coherence_volume d hE hmin hU b c
  constructor
  · filter_upwards [hac.ae_le ((ae_restrict_iff' hK).mp hPsi),hm] with t ht htK
    exact ht htK
  · filter_upwards [hac.ae_le ((ae_restrict_iff' hK).mp hTheta),hm] with t ht htK
    exact ht htK

theorem EvaluationBoundaryData.trace_coherence_L2
    (b : EvaluationBoundaryData d hE hmin hU mu theta psi)
    (c : EvaluationBoundaryData d hE hmin hU mu psi theta) :
    b.psi_L2.toLp b.fPsi=c.theta_L2.toLp c.fTheta ∧
      b.theta_L2.toLp b.fTheta=c.psi_L2.toLp c.fPsi := by
  obtain ⟨hp,ht⟩ := EvaluationBoundaryData.trace_coherence_harmonic d hE hmin hU b c
  exact ⟨b.psi_L2.toLp_congr c.theta_L2 hp,b.theta_L2.toLp_congr c.psi_L2 ht⟩

theorem EvaluationBoundaryData.real_pairing_zero
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (b : EvaluationBoundaryData d hE hmin hU mu theta psi)
    (heq : d.originalAbelMap hE hmin hU theta=d.originalAbelMap hE hmin hU psi) :
    (∫t,(b.fPsi t/d.sourceKernelBranch hE hmin hU psi (-1)-
      b.fTheta t/d.sourceKernelBranch hE hmin hU theta (-1))*conj (b.fTheta t)∂compactCauchyMeasure mu).re=0 := by
  have hz := d.actual_evaluation_source_zero_jump hE hmin hU hmu hgap theta psi (b.nu:Measure ℝ)
    b.support b.product heq b.plus_integrable b.minus_integrable
    (b.source_traces.mono (fun _ ht=>ht.1)) (b.source_traces.mono (fun _ ht=>ht.2))
  have hj := EvaluationBoundaryData.jump_integral d hE hmin hU b
  have hc : I*((2*Real.pi:ℝ):ℂ)≠0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hr := (mul_eq_zero.mp (hj.symm.trans hz)).resolve_left hc
  exact_mod_cast hr

theorem EvaluationBoundaryData.both_real_pairings_zero
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (b : EvaluationBoundaryData d hE hmin hU mu theta psi)
    (c : EvaluationBoundaryData d hE hmin hU mu psi theta)
    (heq : d.originalAbelMap hE hmin hU theta=d.originalAbelMap hE hmin hU psi) :
    (∫t,(b.fPsi t/d.sourceKernelBranch hE hmin hU psi (-1)-
      b.fTheta t/d.sourceKernelBranch hE hmin hU theta (-1))*conj (b.fTheta t)∂compactCauchyMeasure mu).re=0 ∧
    (∫t,(b.fTheta t/d.sourceKernelBranch hE hmin hU theta (-1)-
      b.fPsi t/d.sourceKernelBranch hE hmin hU psi (-1))*conj (b.fPsi t)∂compactCauchyMeasure mu).re=0 := by
  refine ⟨EvaluationBoundaryData.real_pairing_zero d hE hmin hU hmu hgap b heq,?_⟩
  have hc := EvaluationBoundaryData.real_pairing_zero d hE hmin hU hmu hgap c heq.symm
  have hint : (∫t,(b.fTheta t/d.sourceKernelBranch hE hmin hU theta (-1)-
      b.fPsi t/d.sourceKernelBranch hE hmin hU psi (-1))*conj (b.fPsi t)∂compactCauchyMeasure mu)=
      ∫t,(c.fPsi t/d.sourceKernelBranch hE hmin hU theta (-1)-
      c.fTheta t/d.sourceKernelBranch hE hmin hU psi (-1))*conj (c.fTheta t)∂compactCauchyMeasure mu := by
    obtain ⟨hp,ht⟩ := EvaluationBoundaryData.trace_coherence_harmonic d hE hmin hU b c
    apply integral_congr_ae
    filter_upwards [hp,ht] with t htp htt
    rw [htp,htt]
  rw [hint]
  exact hc

theorem EvaluationBoundaryData.equal_bases_and_boundary_classes
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (b : EvaluationBoundaryData d hE hmin hU mu theta psi)
    (c : EvaluationBoundaryData d hE hmin hU mu psi theta)
    (heq : d.originalAbelMap hE hmin hU theta=d.originalAbelMap hE hmin hU psi) :
    d.sourceKernelBranch hE hmin hU psi (-1)=d.sourceKernelBranch hE hmin hU theta (-1) ∧
      b.psi_L2.toLp b.fPsi=b.theta_L2.toLp b.fTheta ∧
      b.theta_L2.toLp b.fTheta=c.theta_L2.toLp c.fTheta := by
  obtain ⟨hp,hq⟩ := EvaluationBoundaryData.both_real_pairings_zero d hE hmin hU hmu hgap b c heq
  have hr (rho : Divisors ℕ) : d.sourceKernelBranch hE hmin hU rho (-1)=
      ((d.sourceKernelBranch hE hmin hU rho (-1)).re:ℂ) := by
    apply Complex.ext
    · rfl
    · exact (d.sourceKernelBranch_negative_one_pos hE hmin hU rho).2
  have hfirst : (∫t,(b.fPsi t/((d.sourceKernelBranch hE hmin hU psi (-1)).re:ℂ)-
      b.fTheta t/((d.sourceKernelBranch hE hmin hU theta (-1)).re:ℂ))*conj (b.fPsi t)∂compactCauchyMeasure mu).re=0 := by
    rw [←hr psi,←hr theta]
    have hint : (∫t,(b.fPsi t/d.sourceKernelBranch hE hmin hU psi (-1)-
        b.fTheta t/d.sourceKernelBranch hE hmin hU theta (-1))*conj (b.fPsi t)∂compactCauchyMeasure mu)=
        -(∫t,(b.fTheta t/d.sourceKernelBranch hE hmin hU theta (-1)-
        b.fPsi t/d.sourceKernelBranch hE hmin hU psi (-1))*conj (b.fPsi t)∂compactCauchyMeasure mu) := by
      rw [←integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall (fun t=>by ring)
    rw [hint,neg_re,hq,neg_zero]
  have hsecond : (∫t,(b.fPsi t/((d.sourceKernelBranch hE hmin hU psi (-1)).re:ℂ)-
      b.fTheta t/((d.sourceKernelBranch hE hmin hU theta (-1)).re:ℂ))*conj (b.fTheta t)∂compactCauchyMeasure mu).re=0 := by
    rw [←hr psi,←hr theta]
    exact hp
  obtain ⟨hab,hclass,_⟩ := normalized_L2_eq_of_real_evaluation b.psi_L2 b.theta_L2
    b.psi_norm_one b.theta_norm_one
    (d.sourceKernelBranch_negative_one_pos hE hmin hU psi).1
    (d.sourceKernelBranch_negative_one_pos hE hmin hU theta).1 hfirst hsecond
  have hbase : d.sourceKernelBranch hE hmin hU psi (-1)=d.sourceKernelBranch hE hmin hU theta (-1) := by
    rw [hr psi,hr theta,hab]
  have hcross := (EvaluationBoundaryData.trace_coherence_L2 d hE hmin hU b c).1
  exact ⟨hbase,hclass,hclass.symm.trans hcross⟩

#print axioms EvaluationBoundaryData.trace_coherence_volume
#print axioms EvaluationBoundaryData.trace_coherence_harmonic
#print axioms EvaluationBoundaryData.trace_coherence_L2
#print axioms EvaluationBoundaryData.real_pairing_zero
#print axioms EvaluationBoundaryData.both_real_pairings_zero
#print axioms EvaluationBoundaryData.equal_bases_and_boundary_classes

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
