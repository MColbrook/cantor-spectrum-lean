module

public import Cantor.InverseSpectral.Comb.VaryingFinite.QuarterClosure

/-! # Actual positive-axis approaches and their one-sided target values -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric
open scoped Topology

theorem tendsto_real_positive_quarter_corner {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[closedQuarterPunctured R] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hR)] with t ht htR
  refine ⟨by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using htR,
    by simpa using ht.le,by simp,Complex.ofReal_ne_zero.mpr ht.ne'⟩

theorem tendsto_imaginary_positive_quarter_corner {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ => (t:ℂ)*I) (𝓝[>] 0) (𝓝[closedQuarterPunctured R] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by
    have hc : Continuous (fun t : ℝ => (t:ℂ)*I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hR)] with t ht htR
  refine ⟨by simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_I,mul_one] using htR,
    by simp,by simpa using ht.le,mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') I_ne_zero⟩

theorem tendsto_add_positive_right (u : ℝ) :
    Tendsto (fun t : ℝ => u+t) (𝓝[>] 0) (𝓝[>] u) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by
    have hc : Continuous (fun t : ℝ => u+t) := by fun_prop
    simpa only [add_zero] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  change u < u+t
  have ht' : 0 < t := ht
  linarith

theorem tendsto_sub_positive_left (u : ℝ) :
    Tendsto (fun t : ℝ => u-t) (𝓝[>] 0) (𝓝[<] u) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by
    have hc : Continuous (fun t : ℝ => u-t) := by fun_prop
    simpa only [sub_zero] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  change u-t < u
  have ht' : 0 < t := ht
  linarith

#print axioms tendsto_real_positive_quarter_corner
#print axioms tendsto_imaginary_positive_quarter_corner
#print axioms tendsto_add_positive_right
#print axioms tendsto_sub_positive_left

end Cantor.InverseSpectral.Comb
