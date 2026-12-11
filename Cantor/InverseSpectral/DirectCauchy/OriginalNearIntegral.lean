module

public import Cantor.InverseSpectral.DirectCauchy.OriginalAnnularDecay
public import Cantor.InverseSpectral.DirectCauchy.NearIntegralBound

/-! # Original hypotheses discharge every near-ball integral premise

Actual harmonic-measure density, the actual local-set comparison and
strict positivity of the actual outer mass supply the inputs of the
independently reviewed finite-cover estimate. The result is a uniform
bound for literal continuous carrier tests and actual point measures.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_near_test_integral_bound {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃C : ℝ,0≤C ∧ ∀c∈compactSpectrum E,∀y : ℝ,0<y → y≤1/64 →
      ∀f : C(compactSpectrum E,ℝ),(∀x,0≤f x) →
      (∀x : compactSpectrum E,x.val∉compactSpectrum E∩closedBall c (16*y) → f x=0) →
        (∫x,f x∂mu ((c:ℂ)+(y:ℂ)*I))≤
          C/(nu.map Subtype.val).real (ball c (32*y))*(∫x,f x∂nu) := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  let eta : ℝ := kap^2/100
  have heta : 0<eta := by dsimp only [eta];positivity
  have hK := isCompact_compactSpectrum hE hmin
  letI : CompactSpace (compactSpectrum E) := isCompact_iff_compactSpace.mp hK
  letI : IsProbabilityMeasure nu := hnu.1
  have hmuR (p : ℂ) : IsProbabilityMeasure ((mu p).map Subtype.val) := by
    letI : IsProbabilityMeasure (mu p) := (hmu p).1
    infer_instance
  have hdK : ∀a∈compactSpectrum E,∀r : ℝ,0<r → r≤1 →
      eta*r≤volume.real (compactSpectrum E∩ball a r) := by
    intro a ha r hr hr1
    have ht := compactSpectrum_density hE hmin hkap hkap1 hd ha hr hr1
    have ht' := ENNReal.toReal_mono
      (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne) ht
    rw [ENNReal.toReal_ofReal (by positivity)] at ht'
    simpa only [Real.ball_eq_Ioo,Measure.real] using! ht'
  obtain ⟨_,w,wp,A,hA,hwm,hwi,hw0,hwK,hrepr,hA1,hwp,hwlp⟩ :=
    actual_original_harmonic_measure_density hE hmin hU hk hden nu hnu
  obtain ⟨B,hB,hratio⟩ :=
    actual_original_harmonic_measure_physical_local_set_comparison hE hmin hU hk hden nu hnu mu hmu
  refine ⟨1601*(6400*A*B/(3*eta)),by positivity,?_⟩
  intro c hc y hy hy1 f hf hfs
  letI : IsProbabilityMeasure (mu ((c:ℂ)+(y:ℂ)*I)) := (hmu _).1
  have hgn := integrable_zeroExtendCarrierData_map hK.isClosed nu f
  have hgm := integrable_zeroExtendCarrierData_map hK.isClosed (mu ((c:ℂ)+(y:ℂ)*I)) f
  have hgs : ∀t∉compactSpectrum E∩closedBall c (16*y),zeroExtendCarrierData f t=0 := by
    intro t ht
    by_cases htK : t∈compactSpectrum E
    · simpa only [zeroExtendCarrierData,dif_pos htK] using! hfs ⟨t,htK⟩ ht
    · simp only [zeroExtendCarrierData,dif_neg htK]
  have ht := near_local_ratio_integral_bound hK hwm hwi.locallyIntegrable hw0 hwK
    hA heta (zero_le_one.trans hB) hA1 hdK (nu.map Subtype.val) hrepr
    (fun p => (mu p).map Subtype.val) hmuR hratio hc hy hy1
    (actual_original_infinity_harmonic_measure_ball_pos hE hmin hU hk hden nu hnu hc (by positivity))
    hgn (zeroExtendCarrierData_nonneg hf) hgs hgm
  rw [integral_zeroExtendCarrierData_map hK.isClosed (mu ((c:ℂ)+(y:ℂ)*I)) f,
    integral_zeroExtendCarrierData_map hK.isClosed nu f] at ht
  exact ht

#print axioms actual_original_near_test_integral_bound

end Cantor.InverseSpectral.DirectCauchy
