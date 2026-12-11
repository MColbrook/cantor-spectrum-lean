module

public import Cantor.InverseSpectral.DirectCauchy.SupportedDirichletDomination
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureInfinity
public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.SetDomination

/-! # Actual harmonic measure satisfies the literal compact-test inequality

The positive Green potential and actual range-preserving Dirichlet
solutions supply every analytic input. The measure is the actual compact
Riesz--Markov harmonic probability measure, pushed to the real line.
Its evaluation identity is applied to the constructed solutions, rather
than assuming a measure comparison or an absolute-continuity conclusion.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology CompactlySupported

theorem compact_test_zero_away {c r : ℝ} (f : C_c(ℝ,ℝ))
    (hs : tsupport f ⊆ ball c r) (t : ℝ) (ht : r ≤ |t-c|) : f t=0 := by
  by_contra hn
  have hmem := hs (subset_tsupport _ hn)
  have hsmall : |t-c| < r := by simpa only [mem_ball,Real.dist_eq] using hmem
  exact (not_lt_of_ge ht) hsmall

theorem actual_harmonic_measure_test_domination {K : Set ℝ} (hK : IsCompact K)
    (hm : 0 < volume.real K) (P : ℂ → ℝ) (hPc : Continuous P)
    (hPh : HarmonicOnNhd P (realCarrier K)ᶜ)
    (hPp : ∀z ∈ (realCarrier K)ᶜ, 0 < P z) (hPz : ∀z ∈ realCarrier K, P z=0)
    (hsolve : ∀f : C(K,ℝ), ∀a b : ℝ, a ≤ b → (∀x,f x∈Icc a b) →
      ∃W : BoundedDirichletInfinityWitness K f, ∀z,W.extension z∈Icc a b)
    (mu : Measure K) (hmu : IsHarmonicMeasureAtInfinity K mu) :
    ∃A : ℝ, 1 ≤ A ∧ HasBallTestDomination K (mu.map Subtype.val) A := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨A,hA,hdom⟩ := exists_uniform_supported_dirichlet_test_domination
  refine ⟨A,hA,?_⟩
  intro c hc r hr hr1 f g hf hg hfs hgs
  let fK : C(K,ℝ) := restrictCarrierDatum K f.toContinuousMap
  let gK : C(K,ℝ) := restrictCarrierDatum K g.toContinuousMap
  obtain ⟨Wf,hWf⟩ := hsolve fK 0 ‖fK‖ (norm_nonneg _) (fun x => ⟨hf x.val,fK.apply_le_norm x⟩)
  obtain ⟨Wg,hWg⟩ := hsolve gK 0 1 (by norm_num) (fun x => hg x.val)
  have h := hdom K hK hm P hPc hPh hPp hPz c r hr f.toContinuousMap g.toContinuousMap hf
    (compact_test_zero_away f hfs) (compact_test_zero_away g hgs) Wf Wg
    (fun z => (hWf z).1) (fun z => (hWg z).1) (fun z => (hWg z).2)
  have hef : (∫x,fK x∂mu)=Wf.value := hmu.2.2 fK Wf
  have heg : (∫x,gK x∂mu)=Wg.value := hmu.2.2 gK Wg
  have hmapf : (∫t,f t∂mu.map Subtype.val)=(∫x,fK x∂mu) := by
    exact integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable
  have hmapg : (∫t,g t∂mu.map Subtype.val)=(∫x,gK x∂mu) := by
    exact integral_map measurable_subtype_coe.aemeasurable g.continuous.aestronglyMeasurable
  rw [hmapf,hmapg,hef,heg]
  exact h

#print axioms compact_test_zero_away
#print axioms actual_harmonic_measure_test_domination

end Cantor.InverseSpectral.DirectCauchy
