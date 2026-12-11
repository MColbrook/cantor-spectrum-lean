module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureLocalTests
public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.LocalMeasureOrder

/-! # Actual point harmonic measure dominates carrier Poisson measure

The lower measure is the genuine Poisson density against restricted
Lebesgue measure. Positive actual Dirichlet solutions supply every
compact-test inequality; canonical measure order gives the inequality
on arbitrary measurable sets. No AC or boundary-density premise is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology CompactlySupported

def carrierPoissonMeasure (K : Set ℝ) (p : ℂ) : Measure ℝ :=
  (volume.restrict K).withDensity (fun t => ENNReal.ofReal (upperHalfPlanePoissonKernel p t))

theorem isFiniteMeasure_carrierPoissonMeasure (K : Set ℝ) (p : ℂ) :
    IsFiniteMeasure (carrierPoissonMeasure K p) :=
  isFiniteMeasure_withDensity_ofReal
    (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel p).restrict.hasFiniteIntegral

theorem carrierPoissonMeasure_le_actual_point {K : Set ℝ}
    (hK : MeasurableSet K)
    (hpositive : ∀f : C(K,ℝ), (∀x,0 ≤ f x) →
      ∃W : BoundedDirichletInfinityWitness K f, ∀z,0 ≤ W.extension z)
    {p : ℂ} (hp : 0 < p.im) (mu : Measure K) (hmu : IsHarmonicMeasureAtPoint K p mu) :
    carrierPoissonMeasure K p ≤ mu.map Subtype.val := by
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsFiniteMeasure (carrierPoissonMeasure K p) := isFiniteMeasure_carrierPoissonMeasure K p
  have ho : (carrierPoissonMeasure K p).restrict univ ≤ (mu.map Subtype.val).restrict univ := by
    apply restrict_le_of_nonneg_integral_compact_tests isOpen_univ
    intro f hf _
    let fK : C(K,ℝ) := restrictCarrierDatum K f.toContinuousMap
    obtain ⟨W,hW⟩ := hpositive fK (fun x => hf x.val)
    obtain ⟨M,hM⟩ := W.bounded
    have hWM (z : ℂ) : W.extension z ≤ M := (le_abs_self _).trans (hM z)
    have hP := carrier_poisson_integral_le_actual_harmonic W.continuous W.harmonic_upper hW hWM K hp
    have hlower : (∫t,f t∂carrierPoissonMeasure K p)=
        ∫t in K,upperHalfPlanePoissonKernel p t*W.extension (t:ℂ) := by
      rw [carrierPoissonMeasure,TauCeti.MeasureTheory.integral_withDensity_ofReal
        (measurable_upperHalfPlanePoissonKernel p).aemeasurable
        (Eventually.of_forall (upperHalfPlanePoissonKernel_nonneg hp.le))]
      simp only [smul_eq_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK] with t ht
      rw [W.trace ⟨t,ht⟩]
      rfl
    have hupper : (∫t,f t∂mu.map Subtype.val)=W.extension p := by
      have hmap : (∫t,f t∂mu.map Subtype.val)=(∫x,fK x∂mu) :=
        integral_map measurable_subtypeVal.aemeasurable f.continuous.aestronglyMeasurable
      exact hmap.trans (hmu.2.2 fK W)
    rw [hlower,hupper]
    exact hP
  simpa only [Measure.restrict_univ] using ho

#print axioms isFiniteMeasure_carrierPoissonMeasure
#print axioms carrierPoissonMeasure_le_actual_point

end Cantor.InverseSpectral.DirectCauchy
