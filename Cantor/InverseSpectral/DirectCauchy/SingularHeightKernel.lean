module

public import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The actual integrable inverse-square-root height kernel

One-dimensional local power integrability and the genuine planar-product
measure equivalence prove integrability across the real axis. The junk
value on the zero-height line is harmless because that line has zero
planar area. No finiteness of an unproved integral is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set MeasureTheory
open scoped Topology

def halfHeightKernel (z : ℂ) : ℝ := ‖z.im‖ ^ (-(1/2 : ℝ))

theorem halfHeightKernel_nonneg (z : ℂ) : 0 ≤ halfHeightKernel z :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem integrableOn_halfHeightKernel_unit_ball :
    IntegrableOn halfHeightKernel (ball (0 : ℂ) 1) := by
  have hline : IntegrableOn (fun t : ℝ => ‖t‖ ^ (-(1/2 : ℝ))) (ball (0 : ℝ) 2) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1/2) (by simp) (by norm_num)
    · apply ae_of_all
      intro t
      simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), le_refl]
    · have hm : Measurable (fun t : ℝ => ‖t‖) := measurable_norm
      exact (hm.aemeasurable.pow_const (-(1/2 : ℝ))).aestronglyMeasurable
  have hside : IntegrableOn (fun t : ℝ => ‖t‖ ^ (-(1/2 : ℝ))) (Icc (-1 : ℝ) 1) := by
    apply hline.mono_set
    intro t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt (by norm_num)
  have hprod := hside.comp_snd (volume.restrict (Icc (-1 : ℝ) 1))
  have hrect : IntegrableOn halfHeightKernel (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) := by
    have hmp := Complex.measurePreserving_measurableEquivRealProd_reProdIm
      (s := Icc (-1 : ℝ) 1) (t := Icc (-1 : ℝ) 1) measurableSet_Icc measurableSet_Icc
    have h := hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := fun q : ℝ × ℝ => ‖q.2‖ ^ (-(1/2 : ℝ)))
    simpa only [Function.comp_def, Complex.measurableEquivRealProd_apply,
      halfHeightKernel, IntegrableOn] using! h.2 hprod
  apply hrect.mono_set
  intro z hz
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  change z.re ∈ Icc (-1 : ℝ) 1 ∧ z.im ∈ Icc (-1 : ℝ) 1
  exact ⟨abs_le.mp ((abs_re_le_norm z).trans hzn.le),
    abs_le.mp ((abs_im_le_norm z).trans hzn.le)⟩

theorem halfHeightKernel_sq {z : ℂ} (hz : z.im ≠ 0) :
    (halfHeightKernel z)^2 = ‖z.im‖⁻¹ := by
  have hp : 0 < ‖z.im‖ := norm_pos_iff.mpr hz
  rw [halfHeightKernel, ←Real.rpow_natCast, ←Real.rpow_mul hp.le]
  norm_num [Real.rpow_neg_one]

#print axioms halfHeightKernel_nonneg
#print axioms integrableOn_halfHeightKernel_unit_ball
#print axioms halfHeightKernel_sq

end Cantor.InverseSpectral.DirectCauchy
