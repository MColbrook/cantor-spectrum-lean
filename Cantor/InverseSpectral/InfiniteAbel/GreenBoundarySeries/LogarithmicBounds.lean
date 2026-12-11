module

public import Cantor.InverseSpectral.InfiniteAbel.GreenExteriorBound
public import Cantor.InverseSpectral.InfiniteAbel.OriginalRegularContinuity
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Genuine uniform bounds for logarithmic Green slices

An actual continuous logarithmic regular part and an actual exterior
bound imply both boundedness of every positive vertical translate and
one integrable compact logarithmic boundary majorant. The pole itself
is retained as the single explicit real exception.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open scoped Topology ENNReal

theorem exists_logarithmic_slice_bounds {u v : ℂ→ℝ} {p : ℝ}
    (hv : Continuous v)
    (hreg : ∀z : ℂ,z≠(p : ℂ) → u z=v z-Real.log ‖z-(p : ℂ)‖)
    {R0 M : ℝ} (hext : ∀z : ℂ,R0≤‖z‖ → u z≤M) :
    ∃C R : ℝ,0≤C ∧ 0<R ∧
      (∀eps : ℝ,0<eps → ∀z : ℂ,eps≤z.im → u z≤C+|Real.log eps|) ∧
      ∀x y : ℝ,x≠p → 0≤y →
        u ((x : ℂ)+(y : ℂ)*I)≤C+(Icc (-R) R).indicator (fun t=>|Real.log (|t-p|)|) x := by
  classical
  let R : ℝ := max R0 1
  have hR : 0<R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hv.continuousOn
  let C : ℝ := max (max B M) 0
  have hC : 0≤C := le_max_right _ _
  have hBC : B≤C := (le_max_left _ _).trans (le_max_left _ _)
  have hMC : M≤C := (le_max_right _ _).trans (le_max_left _ _)
  have hlocal {z : ℂ} (hz : ‖z‖<R) {delta : ℝ} (hd : 0<delta)
      (hdelta : delta≤‖z-(p : ℂ)‖) : u z≤C+|Real.log delta| := by
    have hn : 0<‖z-(p : ℂ)‖ := hd.trans_le hdelta
    have hzp : z≠(p : ℂ) := by intro heq;rw [heq,sub_self,norm_zero] at hn;exact lt_irrefl _ hn
    have hzB : z∈closedBall (0 : ℂ) R := by simpa only [mem_closedBall,dist_zero_right] using hz.le
    have hvB : v z≤B := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB z hzB)
    have hlog := Real.log_le_log hd hdelta
    rw [hreg z hzp]
    linarith [neg_le_abs (Real.log delta)]
  refine ⟨C,R,hC,hR,?_,?_⟩
  · intro eps heps z hzim
    by_cases hz : ‖z‖<R
    · apply hlocal hz heps
      have h := Complex.abs_im_le_norm (z-(p : ℂ))
      simp only [sub_im,ofReal_im,sub_zero] at h
      exact hzim.trans ((le_abs_self z.im).trans h)
    · exact (hext z ((le_max_left R0 1).trans (le_of_not_gt hz))).trans
        (by linarith [abs_nonneg (Real.log eps)])
  · intro x y hxp hy
    let z : ℂ := (x : ℂ)+(y : ℂ)*I
    by_cases hx : x∈Icc (-R) R
    · rw [indicator_of_mem hx]
      by_cases hz : ‖z‖<R
      · apply hlocal hz (abs_pos.mpr (sub_ne_zero.mpr hxp))
        have h := Complex.abs_re_le_norm (z-(p : ℂ))
        simpa only [z,sub_re,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero] using h
      · exact (hext z ((le_max_left R0 1).trans (le_of_not_gt hz))).trans
          (by linarith [abs_nonneg (Real.log |x-p|)])
    · rw [indicator_of_notMem hx,add_zero]
      have habs : R≤|x| := by
        by_contra hn
        have hlt : |x|<R := lt_of_not_ge hn
        exact hx ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩
      have hz : R≤‖z‖ := habs.trans (by
        simpa only [z,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero] using Complex.abs_re_le_norm z)
      exact (hext z ((le_max_left R0 1).trans hz)).trans hMC

#print axioms exists_logarithmic_slice_bounds

end Cantor.InverseSpectral.InfiniteAbel
