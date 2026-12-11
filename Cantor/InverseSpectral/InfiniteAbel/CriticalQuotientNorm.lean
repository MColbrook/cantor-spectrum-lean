module

public import Cantor.InverseSpectral.InfiniteAbel.CompactBoundaryMass
public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenRegularPart
public import Cantor.InverseSpectral.InfiniteAbel.HarmonicNormPower
public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.FiniteCriticalDivision

/-! # Actual regularized finite critical Green divisions

The analytic factor is the literal recursive divided slope of the
actual harmonic-measure Cauchy transform. The genuine compact Green
regular parts cancel every removed critical pole. Every positive norm
power is proved subharmonic on the whole compact resolvent domain.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti

theorem compactCauchyMeasure_null_compl {K : Set ℝ} (hK : MeasurableSet K) (mu : Measure K) :
    compactCauchyMeasure mu Kᶜ=0 := by
  rw [compactCauchyMeasure,Measure.map_apply measurable_subtype_coe hK.compl]
  have heq : Subtype.val ⁻¹' Kᶜ=(∅ : Set K) := by
    ext t
    simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false]
    exact not_not.mpr t.property
  rw [heq,measure_empty]

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def criticalQuotientAnalytic (mu : Measure (compactSpectrum E)) (n : ℕ) : ℂ→ℂ :=
  finiteCriticalDivision (compactCauchyMeasure mu) (d.compactGreenReference hE hmin hU) n

def criticalQuotientWeight (n : ℕ) (w : ℂ) : ℝ :=
  ∑j∈Finset.range n,d.kelvinGreenRegularPart (d.greenReference hE hmin hU j) w

def criticalQuotientNorm (mu : Measure (compactSpectrum E)) (n : ℕ) (w : ℂ) : ℝ :=
  ‖d.criticalQuotientAnalytic hE hmin hU mu n w‖*Real.exp (d.criticalQuotientWeight hE hmin hU n w)

theorem injective_compactGreenReference : Function.Injective (d.compactGreenReference hE hmin hU) := by
  intro i j h
  exact d.greenReference_injective hE hmin hU (spectralCompactification_injective _ _ h)

theorem analyticOnNhd_criticalQuotientAnalytic {mu : Measure (compactSpectrum E)} [IsFiniteMeasure mu]
    (n : ℕ) : AnalyticOnNhd ℂ (d.criticalQuotientAnalytic hE hmin hU mu n) (realCarrier (compactSpectrum E))ᶜ := by
  letI : IsFiniteMeasure (compactCauchyMeasure mu) := by
    change IsFiniteMeasure (mu.map Subtype.val)
    infer_instance
  exact analyticOnNhd_finiteCriticalDivision (isClosed_compactSpectrum hE hmin) (compactCauchyMeasure mu)
    (compactCauchyMeasure_null_compl (isClosed_compactSpectrum hE hmin).measurableSet mu) _ n

theorem harmonicOnNhd_criticalQuotientWeight (n : ℕ) :
    HarmonicOnNhd (d.criticalQuotientWeight hE hmin hU n) (realCarrier (compactSpectrum E))ᶜ := by
  induction n with
  | zero =>
    change HarmonicOnNhd (fun w=>∑j∈Finset.range 0,d.kelvinGreenRegularPart (d.greenReference hE hmin hU j) w) _
    simpa only [Finset.range_zero,Finset.sum_empty] using (harmonicOnNhd_const (0 : ℝ))
  | succ n ih =>
    have hR := d.harmonicOnNhd_kelvinGreenRegularPart hE hmin hU
      (show (d.greenReference hE hmin hU n : ℂ)∈(realCarrier E)ᶜ from
        fun h=>(d.enumeration n).not_mem (d.greenReference_in_gap hE hmin hU n) h.2)
    convert! ih.add hR using 1
    funext w
    simp only [criticalQuotientWeight,Finset.sum_range_succ,Pi.add_apply]

theorem criticalQuotientNorm_nonneg (mu : Measure (compactSpectrum E)) (n : ℕ) (w : ℂ) :
    0≤d.criticalQuotientNorm hE hmin hU mu n w := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem subharmonicOn_criticalQuotientNorm_rpow {mu : Measure (compactSpectrum E)} [IsFiniteMeasure mu]
    (n : ℕ) {beta : ℝ} (hb : 0<beta) :
    SubharmonicOn (fun w=>(d.criticalQuotientNorm hE hmin hU mu n w)^beta) (realCarrier (compactSpectrum E))ᶜ :=
  subharmonicOn_harmonic_weight_norm_rpow (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
    (d.harmonicOnNhd_criticalQuotientWeight hE hmin hU n) (d.analyticOnNhd_criticalQuotientAnalytic hE hmin hU n) hb

theorem continuousOn_criticalQuotientNorm {mu : Measure (compactSpectrum E)} [IsFiniteMeasure mu] (n : ℕ) :
    ContinuousOn (d.criticalQuotientNorm hE hmin hU mu n) (realCarrier (compactSpectrum E))ᶜ := by
  have hA := d.analyticOnNhd_criticalQuotientAnalytic hE hmin hU (mu := mu) n
  have hW := d.harmonicOnNhd_criticalQuotientWeight hE hmin hU n
  have hWc : ContinuousOn (d.criticalQuotientWeight hE hmin hU n) (realCarrier (compactSpectrum E))ᶜ :=
    fun w hw=>(hW w hw).1.continuousAt.continuousWithinAt
  change ContinuousOn (fun w=>‖d.criticalQuotientAnalytic hE hmin hU mu n w‖*
    Real.exp (d.criticalQuotientWeight hE hmin hU n w)) _
  exact hA.continuousOn.norm.mul (Real.continuous_exp.comp_continuousOn hWc)

theorem criticalQuotientNorm_eq_raw {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (n : ℕ) {w : ℂ} (hw0 : w≠0)
    (hw : ∀j<n,w≠(d.compactGreenReference hE hmin hU j : ℂ)) :
    d.criticalQuotientNorm hE hmin hU mu n w=‖resolventTransform (compactCauchyMeasure mu) w‖*
      Real.exp (∑j∈Finset.range n,originalDenjoyGreen d.original (d.greenReference hE hmin hU j) (kelvinCoordinate w)) := by
  have hprod := finiteCriticalDivision_mul_prod (compactCauchyMeasure mu)
    (d.injective_compactGreenReference hE hmin hU) (d.compactGreenReference_cauchy_zero hE hmin hU hmu) n w
  have hn := congrArg norm hprod
  simp only [norm_mul,norm_prod] at hn
  have hS : d.criticalQuotientWeight hE hmin hU n w=
      (∑j∈Finset.range n,originalDenjoyGreen d.original (d.greenReference hE hmin hU j) (kelvinCoordinate w))+
      ∑j∈Finset.range n,Real.log ‖w-(d.compactGreenReference hE hmin hU j : ℂ)‖ := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact d.kelvinGreenRegularPart_identity
      ((hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le)
      hw0 (hw j (Finset.mem_range.mp hj))
  have hExp : Real.exp (∑j∈Finset.range n,Real.log ‖w-(d.compactGreenReference hE hmin hU j : ℂ)‖)=
      ∏j∈Finset.range n,‖w-(d.compactGreenReference hE hmin hU j : ℂ)‖ := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun j hj=>Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hw j (Finset.mem_range.mp hj)))))
  change ‖finiteCriticalDivision (compactCauchyMeasure mu) (d.compactGreenReference hE hmin hU) n w‖*
    Real.exp (d.criticalQuotientWeight hE hmin hU n w)=_
  rw [hS,Real.exp_add,hExp]
  rw [←mul_assoc,mul_right_comm _ _ (∏j∈Finset.range n,‖w-(d.compactGreenReference hE hmin hU j : ℂ)‖),hn]

#print axioms Cantor.InverseSpectral.InfiniteAbel.compactCauchyMeasure_null_compl
#print axioms injective_compactGreenReference
#print axioms analyticOnNhd_criticalQuotientAnalytic
#print axioms harmonicOnNhd_criticalQuotientWeight
#print axioms criticalQuotientNorm_nonneg
#print axioms subharmonicOn_criticalQuotientNorm_rpow
#print axioms continuousOn_criticalQuotientNorm
#print axioms criticalQuotientNorm_eq_raw

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
