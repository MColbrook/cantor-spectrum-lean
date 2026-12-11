module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.TwoSidedTrace
public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit.TwoSidedTrace

/-! # Genuine zero boundary values of the source Green logarithms

The reference real part is the negative actual Green sum. The absolute
value of the signed node real part is bounded by the positive actual
node Green sum. The proved Poisson/Fatou theorem therefore gives zero
traces, without exchanging an infinite series with a boundary limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem referenceGreenLog_re_eq_sum {z : ℂ} (hz : z∉realRay 0) :
    (d.referenceGreenLog hE hmin hU z).re=
      -∑'j,originalDenjoyGreen d.original (d.greenReference hE hmin hU j) z := by
  calc
    _=∑'j,(d.referenceGreenTerm hE hmin hU j z).re :=
      Complex.reCLM.map_tsum (d.summable_referenceGreenTerm hE hmin hU hz)
    _=∑'j,-originalDenjoyGreen d.original (d.greenReference hE hmin hU j) z := by
      apply tsum_congr
      intro j
      exact (negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
        hE hmin hU d.densityConstant_pos _ _ _).2.1 z hz
    _=_ := tsum_neg

theorem norm_nodeGreenLog_re_le_sum (theta : Divisors ℕ) {z : ℂ} (hz : z∉realRay 0) :
    ‖(d.nodeGreenLog hE hmin hU theta z).re‖≤
      ∑'j,originalDenjoyGreen d.original
        (gapNode (d.enumeration j).left (d.enumeration j).right (theta j)) z := by
  let p : ℕ→ℝ := fun j=>gapNode (d.enumeration j).left (d.enumeration j).right (theta j)
  have hp (j : ℕ) : p j∈Icc (d.enumeration j).left (d.enumeration j).right :=
    gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  have hterm (j : ℕ) : ‖(d.nodeGreenTerm hE hmin hU j theta z).re‖=
      originalDenjoyGreen d.original (p j) z := by
    have hL := (negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos hden0 (p j)
      ((hmin.2 (d.enumeration j).left_mem).trans (hp j).1)).2.1 z hz
    have h0 := originalDenjoyGreen_nonneg d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin d.densityConstant_pos hden0 (p j) z
    change ‖(divisorSheetSign (theta j)*negativeBaseGreenLog d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos hden0 (p j) _ z).re‖=_
    by_cases h : 0≤(theta j).sin
    · simp only [divisorSheetSign,if_pos h,one_mul,hL,norm_neg,Real.norm_of_nonneg h0]
    · simp only [divisorSheetSign,if_neg h,neg_one_mul,neg_re,hL,neg_neg,Real.norm_of_nonneg h0]
  have hG := d.summable_originalGreen_at_point hE hmin hU p
    (fun j=>(hmin.2 (d.enumeration j).left_mem).trans (hp j).1)
    (d.summable_originalGreen_closed_gap_poles hE hmin hU p hp) hz
  have hnorm : Summable (fun j=>‖(d.nodeGreenTerm hE hmin hU j theta z).re‖) :=
    hG.congr (fun j=>(hterm j).symm)
  calc
    _=‖∑'j,(d.nodeGreenTerm hE hmin hU j theta z).re‖ :=
      congrArg norm (Complex.reCLM.map_tsum (d.summable_nodeGreenTerm hE hmin hU theta hz))
    _≤∑'j,‖(d.nodeGreenTerm hE hmin hU j theta z).re‖ := norm_tsum_le_tsum_norm hnorm
    _=_ := tsum_congr hterm

theorem compact_sourceGreenLogs_two_sided_zero (theta : Divisors ℕ) :
    ∀ᵐt : ℝ∂volume.restrict (compactSpectrum E),
      (∀aperture : ℝ,0<aperture →
        Tendsto (fun w : ℂ=>(d.referenceGreenLog hE hmin hU (kelvinCoordinate w)).re)
          (𝓝[upperNontangentialCone t aperture] (t : ℂ)) (𝓝 (0 : ℝ)) ∧
        Tendsto (fun w : ℂ=>(d.nodeGreenLog hE hmin hU theta (kelvinCoordinate w)).re)
          (𝓝[upperNontangentialCone t aperture] (t : ℂ)) (𝓝 (0 : ℝ))) ∧
      (∀aperture : ℝ,0<aperture →
        Tendsto (fun w : ℂ=>(d.referenceGreenLog hE hmin hU (kelvinCoordinate w)).re)
          (𝓝[lowerNontangentialCone t aperture] (t : ℂ)) (𝓝 (0 : ℝ)) ∧
        Tendsto (fun w : ℂ=>(d.nodeGreenLog hE hmin hU theta (kelvinCoordinate w)).re)
          (𝓝[lowerNontangentialCone t aperture] (t : ℂ)) (𝓝 (0 : ℝ))) := by
  have hc := d.compactGreen_closed_gap_series_two_sided_zero hE hmin hU
    (d.greenReference hE hmin hU) (fun j=>
      ⟨(d.greenReference_in_gap hE hmin hU j).1.le,(d.greenReference_in_gap hE hmin hU j).2.le⟩)
  have hx := d.compactGreen_closed_gap_series_two_sided_zero hE hmin hU
    (fun j=>gapNode (d.enumeration j).left (d.enumeration j).right (theta j))
    (fun j=>gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j))
  filter_upwards [hc,hx] with t htc htx
  constructor
  · intro aperture ha
    have hev : ∀ᶠw : ℂ in 𝓝[upperNontangentialCone t aperture] (t : ℂ),w.im≠0 :=
      (show ∀ᶠw : ℂ in 𝓝[upperNontangentialCone t aperture] (t : ℂ),
        w∈upperNontangentialCone t aperture from self_mem_nhdsWithin).mono (fun w hw=>ne_of_gt hw.1)
    constructor
    · have ht := (htc.1 aperture ha).neg
      simp only [neg_zero] at ht
      apply ht.congr'
      filter_upwards [hev] with w hw
      exact (d.referenceGreenLog_re_eq_sum hE hmin hU
        (kelvinCoordinate_not_mem_ray_of_im_ne_zero hw)).symm
    · apply squeeze_zero_norm' _ (htx.1 aperture ha)
      exact hev.mono (fun w hw=>d.norm_nodeGreenLog_re_le_sum hE hmin hU theta
        (kelvinCoordinate_not_mem_ray_of_im_ne_zero hw))
  · intro aperture ha
    have hev : ∀ᶠw : ℂ in 𝓝[lowerNontangentialCone t aperture] (t : ℂ),w.im≠0 :=
      (show ∀ᶠw : ℂ in 𝓝[lowerNontangentialCone t aperture] (t : ℂ),
        w∈lowerNontangentialCone t aperture from self_mem_nhdsWithin).mono (fun w hw=>ne_of_lt hw.1)
    constructor
    · have ht := (htc.2 aperture ha).neg
      simp only [neg_zero] at ht
      apply ht.congr'
      filter_upwards [hev] with w hw
      exact (d.referenceGreenLog_re_eq_sum hE hmin hU
        (kelvinCoordinate_not_mem_ray_of_im_ne_zero hw)).symm
    · apply squeeze_zero_norm' _ (htx.2 aperture ha)
      exact hev.mono (fun w hw=>d.norm_nodeGreenLog_re_le_sum hE hmin hU theta
        (kelvinCoordinate_not_mem_ray_of_im_ne_zero hw))

#print axioms referenceGreenLog_re_eq_sum
#print axioms norm_nodeGreenLog_re_le_sum
#print axioms compact_sourceGreenLogs_two_sided_zero

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
