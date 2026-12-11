module

public import Cantor.InverseSpectral.DirectCauchy.OriginalPositiveDirichlet
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureTestDomination
public import Mathlib.Topology.UrysohnsLemma

/-! # Actual open-set harmonic measure tends to one at its carrier points

A genuine continuous Urysohn cutoff equals one at the carrier point
and is supported in the open set. Its actual continuous Dirichlet
extension is bounded above by the actual open-set harmonic measure,
which is at most one. Squeezing proves the boundary limit along every
planar approach. No indicator boundary-value or regularity oracle enters.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology CompactlySupported

theorem actual_harmonic_measure_open_boundary_one {K : Set ℝ}
    (hpositive : ∀f : C(K,ℝ), (∀x,0 ≤ f x) →
      ∃W : BoundedDirichletInfinityWitness K f, ∀z,0 ≤ W.extension z)
    (mu : ℂ → Measure K) (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p))
    {O : Set ℝ} (hO : IsOpen O) {c : ℝ} (hc : c∈K) (hcO : c∈O) :
    Tendsto (fun p : ℂ => ((mu p).map Subtype.val).real O) (𝓝 (c:ℂ)) (𝓝 1) := by
  obtain ⟨g,hgA,hgc,hgs,hg⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hO
      (singleton_subset_iff.mpr hcO)
  let gC : C_c(ℝ,ℝ) := ⟨g,hgc⟩
  let gK : C(K,ℝ) := restrictCarrierDatum K g
  obtain ⟨W,hW⟩ := hpositive gK (fun x => (hg x.val).1)
  have hWc : W.extension (c:ℂ)=1 := by
    rw [W.trace ⟨c,hc⟩]
    exact hgA (mem_singleton c)
  have hWlim := W.continuous.tendsto (c:ℂ)
  rw [hWc] at hWlim
  have hzero (t : ℝ) (ht : t∉O) : gC t=0 := by
    by_contra hn
    exact ht (hgs (subset_tsupport _ hn))
  have hlow (p : ℂ) : W.extension p ≤ ((mu p).map Subtype.val).real O := by
    letI : IsProbabilityMeasure (mu p) := (hmu p).1
    have hmap : (∫t,gC t∂(mu p).map Subtype.val)=(∫x,gK x∂mu p) :=
      integral_map measurable_subtypeVal.aemeasurable gC.continuous.aestronglyMeasurable
    calc
      W.extension p = ∫t,gC t∂(mu p).map Subtype.val := ((hmu p).2.2 gK W).symm.trans hmap.symm
      _ = ∫t in O,gC t∂(mu p).map Subtype.val :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ ≤ ∫t in O,(1:ℝ)∂(mu p).map Subtype.val :=
        integral_mono_ae gC.integrable.restrict (integrable_const _)
          (Eventually.of_forall (fun t => (hg t).2))
      _ = ((mu p).map Subtype.val).real O := by simp
  have hhigh (p : ℂ) : ((mu p).map Subtype.val).real O ≤ 1 := by
    letI : IsProbabilityMeasure (mu p) := (hmu p).1
    exact measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hWlim tendsto_const_nhds hlow hhigh

#print axioms actual_harmonic_measure_open_boundary_one

end Cantor.InverseSpectral.DirectCauchy
