module

public import Cantor.InverseSpectral.Comb.QuarterCornerEstimate

/-! # Genuine approaches to the quarter corner -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric
open scoped Topology

theorem isOpen_openQuarterDisk (R : ℝ) : IsOpen (openQuarterDisk R) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im))

theorem mem_closure_openQuarterDisk {R : ℝ} {z : ℂ}
    (hnorm : ‖z‖ < R) (hre : 0 ≤ z.re) (him : 0 ≤ z.im) :
    z ∈ closure (openQuarterDisk R) := by
  apply Metric.mem_closure_iff.mpr
  intro epsilon hepsilon
  let a : ℝ := min (R-‖z‖) epsilon/4
  have ha : 0 < a := div_pos (lt_min (sub_pos.mpr hnorm) hepsilon) (by norm_num)
  let delta : ℂ := (a:ℂ)+(a:ℂ)*I
  have hn : ‖delta‖ ≤ 2*a := by
    have h := norm_add_le (a:ℂ) ((a:ℂ)*I)
    simpa only [delta,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,norm_I,mul_one,two_mul] using h
  have hd : ‖delta‖ < epsilon := by
    have hm := min_le_right (R-‖z‖) epsilon
    dsimp only [a] at hn
    linarith
  have hzn : ‖z+delta‖ < R := by
    have hm := min_le_left (R-‖z‖) epsilon
    have ht := norm_add_le z delta
    dsimp only [a] at hn
    linarith
  refine ⟨z+delta,⟨hzn,?_,?_⟩,?_⟩
  · simp only [Complex.add_re,delta,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    linarith
  · simp only [Complex.add_im,delta,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    linarith
  · simpa only [dist_eq_norm,sub_add_cancel_left,norm_neg] using hd

theorem zero_mem_closure_openQuarterDisk {R : ℝ} (hR : 0 < R) :
    (0:ℂ) ∈ closure (openQuarterDisk R) := by
  apply Metric.mem_closure_iff.mpr
  intro epsilon hepsilon
  let a : ℝ := min R epsilon/4
  have ha : 0 < a := div_pos (lt_min hR hepsilon) (by norm_num)
  let z : ℂ := (a:ℂ)+(a:ℂ)*I
  have hn : ‖z‖ ≤ 2*a := by
    have h := norm_add_le (a:ℂ) ((a:ℂ)*I)
    simpa only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,norm_I,mul_one,two_mul] using h
  have hR' : ‖z‖ < R := by
    have hm := min_le_left R epsilon
    dsimp only [a] at hn
    linarith
  have he' : ‖z‖ < epsilon := by
    have hm := min_le_right R epsilon
    dsimp only [a] at hn
    linarith
  refine ⟨z,⟨hR',?_,?_⟩,?_⟩
  · simpa [z] using ha
  · simpa [z] using ha
  · simpa only [dist_zero_left] using he'

theorem zero_mem_closure_closedQuarterPunctured {R : ℝ} (hR : 0 < R) :
    (0:ℂ) ∈ closure (closedQuarterPunctured R) := by
  apply closure_mono (show openQuarterDisk R ⊆ closedQuarterPunctured R from ?_)
    (zero_mem_closure_openQuarterDisk hR)
  intro z hz
  refine ⟨hz.1,hz.2.1.le,hz.2.2.le,?_⟩
  intro h
  simpa only [h,Complex.zero_re,lt_self_iff_false] using hz.2.1

theorem quarter_corner_estimate_of_known_limit {f : ℂ → ℂ} {R M : ℝ} {v : ℂ}
    (hR : 0 < R) (hfc : ContinuousOn f (closedQuarterPunctured R))
    (hfd : DifferentiableOn ℂ f (openQuarterDisk R))
    (hreal : ∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 → (f z).im = 0)
    (hbound : ∀ z ∈ closedQuarterPunctured R, ‖f z‖ ≤ M)
    (hlim : Tendsto f (𝓝[closedQuarterPunctured R] (0:ℂ)) (𝓝 v)) :
    ∀ z ∈ closedQuarterPunctured R, ‖f z-v‖ ≤ (2*M/(R^2))*‖z‖^2 := by
  haveI : (𝓝[closedQuarterPunctured R] (0:ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_closedQuarterPunctured hR)
  obtain ⟨g,V,hgd,hV,hgb,hge,hmod,hVlim⟩ :=
    exists_quarter_corner_extension hR hfc hfd hreal hbound
  have heq : V = v := tendsto_nhds_unique hVlim hlim
  simpa only [heq] using hmod

#print axioms zero_mem_closure_openQuarterDisk
#print axioms isOpen_openQuarterDisk
#print axioms mem_closure_openQuarterDisk
#print axioms zero_mem_closure_closedQuarterPunctured
#print axioms quarter_corner_estimate_of_known_limit

end Cantor.InverseSpectral.Comb
