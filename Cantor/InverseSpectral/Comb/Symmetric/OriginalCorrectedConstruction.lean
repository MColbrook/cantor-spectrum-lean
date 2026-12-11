module

public import Cantor.InverseSpectral.Comb.Symmetric.OriginalCorrectedData

/-! # The original homogeneous spectrum constructs its actual corrected approximation

Only the manuscript's original closedness, minimum, unboundedness,
homogeneity and summable-gap assumptions occur. Every finite corrected
spectrum, its exact slit coordinates, original physical budget, actual
map limit, actual physical endpoint limits and whole-plane Martin limit
are constructed. Original critical-root witnesses remain available for
the genuine harmonic-coordinate and Abel-map constructions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Bornology Function TauCeti UpperHalfPlane MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

theorem exists_actual_corrected_data {E : Set ℝ} [Infinite (ComplementaryGap E)]
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    Nonempty (OriginalCorrectedData E) := by
  classical
  let kap : ℝ := min kappa 1
  have hk : 0<kap := lt_min hkappa zero_lt_one
  have hk1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  obtain ⟨enum,c,A,Pi,hc,hAc,hAd,hder,hAb,hA0,hAp,hApClosed,hnegative,hmono,hzeroE,
    hposition,hheight,hheightPos,hgaps,hfront,hAn,O,labels,s,Theta,ha,hb,hs,hbudget,hconv,hAeq,
    hroot,hbaseLimit,hheightLimit,hcorrected⟩ :=
      exists_actual_original_comb_with_budgeted_truncations hE hmin hU hk hd hgap
  choose K hKb hKh hKbij hKg using hcorrected
  have hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet :=
    hconv.differentiableOn (Eventually.of_forall (fun n z hz =>
      ((O (s n)).hasDerivAt_finiteQuasimomentum hz).differentiableAt.differentiableWithinAt))
      isOpen_upperHalfPlaneSet
  have hThetaInj : InjOn Theta upperHalfPlaneSet := by
    intro z hz w hw heq
    apply hAb.injOn hz hw
    simpa only [hAeq,spectralLimitExtension_eq hTheta hz,spectralLimitExtension_eq hTheta hw] using heq
  have hApos : ∀z∈upperHalfPlaneSet,0<(A z).im := fun z hz => (hAb.mapsTo hz).2.1
  have hrealIm (x : ℝ) : (A (x:ℂ)).im=infiniteMartin O (x:ℂ) := by
    rw [hAeq]
    exact actual_spectralLimitExtension_real_im enum O labels ha hb hbudget hE hmin hU hk hk1 hd
      hs hTheta hconv x
  have hPiPosition : ∀j,Pi.position j=infiniteSlitBase Theta c j := by
    intro j
    simpa only [infiniteSlitBase,hAeq] using hposition j
  have hPiHeight : ∀j,Pi.height j=infiniteSlitHeight O c j := by
    intro j
    exact (hheight j).trans (hrealIm (c j))
  have hMap : MapsTo (spectralLimitExtension Theta) upperHalfPlaneSet Pi.domain := by
    rw [←hAeq]
    exact hAb.mapsTo
  obtain ⟨hlval,hrval,hlheight,hrheight,hlside,hrside⟩ :=
    original_slit_access_of_actual_prefixes enum O labels ha hb hbudget hE hmin hU hk hk1 hd
      hs hTheta hconv hc hroot hThetaInj Pi hMap hPiPosition hPiHeight
  rw [←hAeq] at hlval hrval hlheight hrheight hlside hrside
  obtain ⟨t,ht,hKconv⟩ := exists_actual_corrected_prefix_map_subsequence Pi labels K hKb hKh hKg
    hAc hAd hAb hA0 hApClosed hAn
  have hEndpoints := corrected_prefix_actual_endpoint_tails Pi labels K hc hKb hKh hKg ht hKconv
    hAc hAd hAb hmono hlval hrval hlheight hrheight hlside hrside
  have hMartin : TendstoLocallyUniformly (fun n => (K (t n)).finiteMartin)
      (evenImaginaryExtension A) atTop := by
    apply tendstoLocallyUniformly_finiteMartin_of_nonnegative_endpoint_limits
      (fun n => K (t n)) (fun n => hKg (t n)) hKconv hAc hApos hnegative
    intro x hx
    by_cases hxE : x∈E
    · exact Or.inl (hzeroE x hxE)
    · obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hx hxE
      obtain ⟨n0,i,hil,hir⟩ := hEndpoints (enum.symm g)
      refine Or.inr ⟨g.left,g.right,hg,n0,i,?_,?_⟩
      · simpa only [enum.apply_symm_apply] using hil
      · simpa only [enum.apply_symm_apply] using hir
  have hMcont := continuous_infiniteMartin enum O labels ha hb hbudget hE hmin hU hk hk1 hd
  have hEqH : EqOn (fun z : ℂ => (A z).im) (infiniteMartin O) upperHalfPlaneSet := by
    intro z hz
    change (A z).im=infiniteMartin O z
    rw [hAeq,spectralLimitExtension_eq hTheta hz]
    exact (infiniteMartin_eq_im_spectral_limit enum O labels ha hb hbudget hs hconv hz).symm
  have hAcClosure : ContinuousOn A (closure upperHalfPlaneSet) := by
    simpa only [Complex.closure_setOfPred_lt_im] using hAc
  have hEqClosure := hEqH.of_subset_closure
    (Complex.continuous_im.comp_continuousOn hAcClosure) hMcont.continuousOn
    subset_closure Subset.rfl
  have hMfold (z : ℂ) : infiniteMartin O (upperFold z)=infiniteMartin O z := by
    simp only [infiniteMartin,FiniteGapData.finiteMartin,evenImaginaryExtension,
      upperFold_of_im_nonneg (upperFold_im_nonneg z)]
  have hEven : evenImaginaryExtension A=infiniteMartin O := by
    funext z
    have hmem : upperFold z∈closure upperHalfPlaneSet := by
      rw [Complex.closure_setOfPred_lt_im]
      exact upperFold_im_nonneg z
    exact (hEqClosure hmem).trans (hMfold z)
  rw [hEven] at hMartin
  exact ⟨{
    enumeration := enum
    densityConstant := kap
    densityConstant_pos := hk
    densityConstant_le_one := hk1
    density := hd
    original := O
    labels := labels
    original_left := ha
    original_right := hb
    original_budget := hbudget
    original_subsequence := s
    original_subsequence_strictMono := hs
    theta := Theta
    theta_holomorphic := hTheta
    theta_injective := hThetaInj
    theta_convergence := hconv
    critical := c
    critical_in_gap := hc
    critical_convergence := hroot
    spectralMap := A
    spectralMap_eq := hAeq
    spectralMap_continuous := hAc
    spectralMap_holomorphic := hAd
    comb := Pi
    spectralMap_bijective := hAb
    spectralMap_zero := hA0
    spectralMap_negative := hnegative
    spectralMap_real_order := hmono
    spectralMap_zero_on_carrier := hzeroE
    position := hposition
    height := hheight
    height_pos := hheightPos
    corrected := K
    corrected_position := hKb
    corrected_height := hKh
    corrected_budget := hKg
    corrected_subsequence := t
    corrected_subsequence_strictMono := ht
    corrected_map_convergence := hKconv
    corrected_endpoint_convergence := hEndpoints
    corrected_martin_convergence := hMartin }⟩

#print axioms exists_actual_corrected_data

end Cantor.InverseSpectral.Comb
