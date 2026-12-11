module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The real logarithmic bathtub lower bound

Among measurable sets of fixed finite length, the centered interval
minimizes the logarithmic integral at its center. The proof is direct:
subtract log R, compare the two literal indicators pointwise away from
one null point, and integrate the exact canonical logarithm primitive.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real TauCeti Metric Bornology Filter
open scoped Topology ENNReal Interval

theorem integral_log_abs_centered_interval (y : ℝ) {R : ℝ} (hR : 0<R) :
    (∫x in Icc (y-R) (y+R),Real.log |y-x|)=2*R*(Real.log R-1) := by
  simp_rw [Real.log_abs]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : y-R≤y+R),
    intervalIntegral.integral_comp_sub_left]
  rw [show y-(y+R)=-R by ring,show y-(y-R)=R by ring,integral_log,Real.log_neg_eq_log]
  ring

theorem integral_log_abs_sub_ge_mass_log_sub {A : Set ℝ} (hA : MeasurableSet A)
    (hbounded : IsBounded A) (y : ℝ) {R : ℝ} (hR : 0<R) :
    volume.real A*Real.log R-2*R≤∫x in A,Real.log |y-x| := by
  classical
  let g : ℝ→ℝ := fun x=>Real.log |y-x|-Real.log R
  let J : Set ℝ := Icc (y-R) (y+R)
  have hlogA : IntegrableOn (fun x=>Real.log |y-x|) A := by
    simpa only [Real.norm_eq_abs] using
      ((locallyIntegrable_log_norm_sub (μ:=volume) y).integrableOn_isCompact hbounded.isCompact_closure).mono_set subset_closure
  have hlogJ : IntegrableOn (fun x=>Real.log |y-x|) J := by
    simpa only [Real.norm_eq_abs] using
      (locallyIntegrable_log_norm_sub (μ:=volume) y).integrableOn_isCompact (isCompact_Icc : IsCompact J)
  have hfiniteA : volume A≠∞ := ne_of_lt hbounded.measure_lt_top
  have hgA : IntegrableOn g A := hlogA.sub (integrableOn_const hfiniteA)
  have hgJ : IntegrableOn g J := hlogJ.sub (integrableOn_const measure_Icc_lt_top.ne)
  have hae : ∀ᵐx : ℝ∂volume,x≠y := by
    rw [ae_iff]
    simpa using (measure_singleton y : volume ({y}:Set ℝ)=0)
  have hind : ∀ᵐx : ℝ∂volume,J.indicator g x≤A.indicator g x := by
    filter_upwards [hae] with x hxy
    have hpos : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
    by_cases hxJ : x∈J <;> by_cases hxA : x∈A
    · simp only [Set.indicator_of_mem hxJ,Set.indicator_of_mem hxA,le_refl]
    · rw [Set.indicator_of_mem hxJ,Set.indicator_of_notMem hxA]
      have hdist : |y-x|≤R := abs_le.mpr ⟨by linarith [hxJ.2],by linarith [hxJ.1]⟩
      exact sub_nonpos.mpr (Real.log_le_log hpos hdist)
    · rw [Set.indicator_of_notMem hxJ,Set.indicator_of_mem hxA]
      have hdist : R≤|y-x| := by
        by_contra! h
        exact hxJ ⟨by linarith [(abs_lt.mp h).2],by linarith [(abs_lt.mp h).1]⟩
      exact sub_nonneg.mpr (Real.log_le_log hR hdist)
    · simp only [Set.indicator_of_notMem hxJ,Set.indicator_of_notMem hxA,le_refl]
  have hgiJ : Integrable (J.indicator g) := (integrable_indicator_iff measurableSet_Icc).mpr hgJ
  have hgiA : Integrable (A.indicator g) := (integrable_indicator_iff hA).mpr hgA
  have hcomp := integral_mono_ae hgiJ hgiA hind
  rw [integral_indicator measurableSet_Icc,integral_indicator hA] at hcomp
  have hvolume : volume.real J=2*R := by
    rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  have hJvalue : (∫x in J,g x)=-2*R := by
    rw [show (fun x=>g x)=(fun x=>Real.log |y-x|-Real.log R) by rfl,
      integral_sub hlogJ (integrableOn_const measure_Icc_lt_top.ne),setIntegral_const,
      integral_log_abs_centered_interval y hR,hvolume,smul_eq_mul]
    ring
  change (∫x in J,g x)≤∫x in A,g x at hcomp
  rw [hJvalue] at hcomp
  change -2*R≤∫x in A,Real.log |y-x|-Real.log R at hcomp
  rw [integral_sub hlogA (integrableOn_const hfiniteA),setIntegral_const,smul_eq_mul] at hcomp
  linarith

theorem integral_log_abs_bathtub_lower {A : Set ℝ} (hA : MeasurableSet A)
    (hbounded : IsBounded A) (hm : 0<volume.real A) (y : ℝ) :
    volume.real A*(Real.log (volume.real A/2)-1)≤∫x in A,Real.log |y-x| := by
  have h := integral_log_abs_sub_ge_mass_log_sub hA hbounded y (half_pos hm)
  linarith

#print axioms integral_log_abs_centered_interval
#print axioms integral_log_abs_sub_ge_mass_log_sub
#print axioms integral_log_abs_bathtub_lower

end Cantor.InverseSpectral.HomogeneousPW
