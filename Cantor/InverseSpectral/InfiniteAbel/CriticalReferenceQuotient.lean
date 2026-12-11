module

public import Cantor.InverseSpectral.InfiniteAbel.CriticalQuotientUniform
public import Cantor.InverseSpectral.InfiniteAbel.GreenReferenceSeries

/-! # Actual nonreal critical-reference quotient controlled by a global majorant

The genuine finite reference products converge to the literal normalized
Green product. Their exact norms identify the finite critical-division
limit with CT/Bcrit. The already constructed single whole-domain
harmonic bound passes to this limit. No single-valued global quotient
branch or evaluation-differential membership is asserted here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem norm_referenceGreenFiniteProduct (n : ℕ) {z : ℂ} (hz : z∉realRay 0) :
    ‖∏j∈Finset.range n,Complex.exp (d.referenceGreenTerm hE hmin hU j z)‖=
      Real.exp (-(∑j∈Finset.range n,originalDenjoyGreen d.original (d.greenReference hE hmin hU j) z)) := by
  have hRe (j : ℕ) : (d.referenceGreenTerm hE hmin hU j z).re=
      -originalDenjoyGreen d.original (d.greenReference hE hmin hU j) z := by
    unfold referenceGreenTerm
    exact (negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos _ _ _).2.1 z hz
  rw [norm_prod]
  simp_rw [Complex.norm_exp,hRe]
  rw [←Real.exp_sum,Finset.sum_neg_distrib]

theorem tendsto_criticalQuotientNorm_reference_ratio {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) {w : ℂ} (hw : w.im≠0) :
    Tendsto (fun n=>d.criticalQuotientNorm hE hmin hU mu n w) atTop
      (𝓝 (‖resolventTransform (compactCauchyMeasure mu) w‖/
        ‖d.referenceGreenProduct hE hmin hU (kelvinCoordinate w)‖)) := by
  have hw0 : w≠0 := fun h=>hw (by rw [h,zero_im])
  have hSq : Complex.normSq w≠0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hw0))
  have hTim : (kelvinCoordinate w).im≠0 := by
    simp only [kelvinCoordinate,sub_im,one_im,sub_zero,Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hw) hSq
  have hCut : kelvinCoordinate w∉realRay 0 := fun h=>hTim h.1
  have hEq (n : ℕ) : d.criticalQuotientNorm hE hmin hU mu n w=
      ‖resolventTransform (compactCauchyMeasure mu) w‖/
        ‖∏j∈Finset.range n,Complex.exp (d.referenceGreenTerm hE hmin hU j (kelvinCoordinate w))‖ := by
    have hne (j : ℕ) (_hj : j<n) : w≠(d.compactGreenReference hE hmin hU j : ℂ) :=
      fun h=>hw (by rw [h,ofReal_im])
    have hP0 : (∏j∈Finset.range n,Complex.exp (d.referenceGreenTerm hE hmin hU j (kelvinCoordinate w)))≠0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _=>Complex.exp_ne_zero _)
    apply (eq_div_iff (norm_ne_zero_iff.mpr hP0)).mpr
    rw [d.criticalQuotientNorm_eq_raw hE hmin hU hmu n hw0 hne,
      d.norm_referenceGreenFiniteProduct hE hmin hU n hCut,mul_assoc,←Real.exp_add,
      add_neg_cancel,Real.exp_zero,mul_one]
  have hP := (d.hasProd_referenceGreenProduct hE hmin hU hCut).tendsto_prod_nat
  have hB0 : d.referenceGreenProduct hE hmin hU (kelvinCoordinate w)≠0 := Complex.exp_ne_zero _
  have hlim := (tendsto_const_nhds (x := ‖resolventTransform (compactCauchyMeasure mu) w‖)).div
    hP.norm (norm_ne_zero_iff.mpr hB0)
  exact hlim.congr' (Eventually.of_forall (fun n=>(hEq n).symm))

theorem exists_actual_critical_reference_quotient_majorant {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    ∃beta : ℝ,0<beta ∧ beta<1 ∧ ∃H : ℂ→ℝ,
      HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      (∀w∈(realCarrier (compactSpectrum E))ᶜ,0≤H w) ∧
      ∀w : ℂ,w.im≠0 →
        ‖resolventTransform (compactCauchyMeasure mu) w/
          d.referenceGreenProduct hE hmin hU (kelvinCoordinate w)‖^beta≤H w := by
  obtain ⟨beta,hb,hb1,H,hH,hH0,hBound⟩ := d.exists_actual_uniform_criticalQuotient_majorant hE hmin hU hmu
  refine ⟨beta,hb,hb1,H,hH,hH0,?_⟩
  intro w hw
  have hwO : w∈(realCarrier (compactSpectrum E))ᶜ := fun h=>hw h.1
  have hlim := (d.tendsto_criticalQuotientNorm_reference_ratio hE hmin hU hmu hw).rpow_const
    (p := beta) (Or.inr hb.le)
  have h := le_of_tendsto hlim (Eventually.of_forall (fun n=>hBound n w hwO))
  simpa only [norm_div] using h

#print axioms norm_referenceGreenFiniteProduct
#print axioms tendsto_criticalQuotientNorm_reference_ratio
#print axioms exists_actual_critical_reference_quotient_majorant

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
