module

public import Cantor.InverseSpectral.DirectCauchy.ScaledFarPointInfinity
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureTestDomination
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasurePoint

/-! # Actual harmonic measures satisfy the localized point/infinity tests

Both measures evaluate every actual Dirichlet extension. The supported
point/infinity comparison therefore becomes the literal product of four
integrals, with no division and no positive-denominator assumption.
The constant is uniform in centre, radius, far point and boundary data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology CompactlySupported

theorem actual_harmonic_measure_local_test_comparison {K : Set ℝ}
    (hK : IsCompact K) (hm : 0 < volume.real K) (hK01 : K ⊆ Icc 0 1)
    (P : ℂ → ℝ) (hPc : Continuous P) (hPh : HarmonicOnNhd P (realCarrier K)ᶜ)
    (hPp : ∀z ∈ (realCarrier K)ᶜ, 0 < P z) (hPz : ∀z ∈ realCarrier K, P z=0)
    (hpositive : ∀f : C(K,ℝ), (∀x,0 ≤ f x) →
      ∃W : BoundedDirichletInfinityWitness K f, ∀z,0 ≤ W.extension z)
    (mu : Measure K) (hmu : IsHarmonicMeasureAtInfinity K mu)
    (nu : ℂ → Measure K) (hnu : ∀p,IsHarmonicMeasureAtPoint K p (nu p)) :
    ∃A : ℝ, 1 ≤ A ∧ ∀c r : ℝ, 0 < r → ∀z : ℂ, 2 ≤ ‖z‖ →
      ∀f g : C_c(ℝ,ℝ), (∀t,0 ≤ f t) → (∀t,0 ≤ g t) →
      tsupport f ⊆ ball c r → tsupport g ⊆ ball c r →
        (∫t,f t∂(nu (denjoySimilarity c (2*r) z)).map Subtype.val)*(∫t,g t∂mu.map Subtype.val) ≤
          A*(∫t,f t∂mu.map Subtype.val)*(∫t,g t∂(nu (denjoySimilarity c (2*r) z)).map Subtype.val) := by
  obtain ⟨A,hA,hcomp⟩ := exists_uniform_scaled_far_point_infinity_ratio_on_unit_carrier
  refine ⟨A,hA,?_⟩
  intro c r hr z hz f g hf hg hfs hgs
  let fK : C(K,ℝ) := restrictCarrierDatum K f.toContinuousMap
  let gK : C(K,ℝ) := restrictCarrierDatum K g.toContinuousMap
  obtain ⟨Wf,hWf⟩ := hpositive fK (fun x => hf x.val)
  obtain ⟨Wg,hWg⟩ := hpositive gK (fun x => hg x.val)
  have htf := supported_dirichlet_is_scaled_test hK.isClosed hK.isBounded hm f.toContinuousMap
    (compact_test_zero_away f hfs) Wf hWf
  have htg := supported_dirichlet_is_scaled_test hK.isClosed hK.isBounded hm g.toContinuousMap
    (compact_test_zero_away g hgs) Wg hWg
  have h := hcomp K hK.isClosed hK01 P hPc hPh hPp hPz c (2*r) (by positivity)
    Wf.toBCF Wg.toBCF htf htg Wf.value Wg.value Wf.limit Wg.limit z hz
  let p : ℂ := denjoySimilarity c (2*r) z
  have hmap (q : C_c(ℝ,ℝ)) (rho : Measure K) :
      (∫t,q t∂rho.map Subtype.val)=(∫x,(restrictCarrierDatum K q.toContinuousMap) x∂rho) :=
    integral_map measurable_subtypeVal.aemeasurable q.continuous.aestronglyMeasurable
  rw [hmap f (nu p),hmap g mu,hmap f mu,hmap g (nu p)]
  rw [(hnu p).2.2 fK Wf,hmu.2.2 gK Wg,hmu.2.2 fK Wf,(hnu p).2.2 gK Wg]
  exact h

#print axioms actual_harmonic_measure_local_test_comparison

end Cantor.InverseSpectral.DirectCauchy
