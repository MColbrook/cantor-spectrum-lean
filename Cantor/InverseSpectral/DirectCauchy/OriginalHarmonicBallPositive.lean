module

public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicPoissonLower
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureComparison

/-! # Actual harmonic measure at infinity charges every carrier-centred ball

The proved actual point-annulus mass is positive. Actual point/infinity
absolute continuity transfers that nonzero mass to the actual harmonic
measure at infinity. No positivity, support-equality or doubling premise
is inserted into this original-hypothesis conclusion.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_infinity_harmonic_measure_ball_pos {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    {c r : ℝ} (hc : c∈compactSpectrum E) (hr : 0 < r) :
    0 < (mu.map Subtype.val).real (ball c r) := by
  letI : IsProbabilityMeasure mu := hmu.1
  let K : Set ℝ := compactSpectrum E
  have hK : IsCompact K := isCompact_compactSpectrum hE hmin
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : ℝ := min r 1
  have hR : 0 < R := lt_min hr zero_lt_one
  have hR1 : R ≤ 1 := min_le_right _ _
  have hRr : R ≤ r := min_le_left _ _
  let p : ℂ := (c:ℂ)+(R:ℂ)*I
  have hp : p∈(realCarrier K)ᶜ := by
    intro h
    have him : p.im=R := by simp [p]
    have hz : p.im=0 := h.1
    linarith
  obtain ⟨nu,hnu⟩ := exists_actual_homogeneous_point_harmonic_measure hE hmin hU hk hden p
  letI : IsProbabilityMeasure nu := hnu.1
  obtain ⟨eta,heta,hannulus⟩ :=
    exists_actual_original_point_harmonic_measure_annulus_lower hE hmin hU hk hden
  have ha := hannulus c hc R hR hR1 (4/eta) le_rfl nu hnu
  have hpos : 0 < (nu.map Subtype.val).real (ball c r) := by
    apply (div_pos heta (by positivity : 0 < 10*Real.pi)).trans_le
    exact ha.trans (measureReal_mono (fun t ht =>
      (ball_subset_ball hRr) ht.2.1))
  obtain ⟨C,hC,hleft,hright,hac,hrev⟩ :=
    harmonic_measures_point_infinity_comparable hK.isClosed (compactSpectrum_subset_unit_interval hmin)
      (actual_original_positive_dirichlet_solutions hE hmin hU hk hden) hp hnu hmu
  by_contra hn
  have hzero : (mu.map Subtype.val).real (ball c r)=0 :=
    le_antisymm (le_of_not_gt hn) measureReal_nonneg
  have hzero' : (mu.map Subtype.val) (ball c r)=0 :=
    (measureReal_eq_zero_iff (measure_ne_top (mu.map Subtype.val) (ball c r))).mp hzero
  have hpre : mu (Subtype.val ⁻¹' ball c r)=0 := by
    simpa only [Measure.map_apply measurable_subtypeVal measurableSet_ball] using hzero'
  have hnu0 : (nu.map Subtype.val) (ball c r)=0 := by
    rw [Measure.map_apply measurable_subtypeVal measurableSet_ball]
    exact hac hpre
  have hnuReal0 : (nu.map Subtype.val).real (ball c r)=0 :=
    (measureReal_eq_zero_iff (measure_ne_top (nu.map Subtype.val) (ball c r))).mpr hnu0
  exact hpos.ne' hnuReal0

#print axioms actual_original_infinity_harmonic_measure_ball_pos

end Cantor.InverseSpectral.DirectCauchy
