module

public import Cantor.InverseSpectral.Comb.VaryingFinite.SlitCornerGeometry
public import Cantor.InverseSpectral.Comb.CorrectedTransition.RealInverseLimits

/-! # Genuine real inverse limits on both axes at each finite slit corner

Each vertical axis value uses an actual physical half-gap preimage and
the proved oriented inverse limit. Each horizontal axis value uses the
ordinary real inverse. Thus the hypotheses of quarter-corner reflection
are discharged without a corner value or inverse-continuity oracle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N) (j : Fin N) {R : ℝ}

theorem slitLeftCorner_inverse_axis_limits (hbase : R < D.finiteSlitBase j)
    (hheight : R < D.finiteSlitHeight j)
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    ∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 →
      ∃ v : ℝ, Tendsto
        (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet ∘ D.slitLeftCornerTarget j)
        (𝓝[openQuarterDisk R] z) (𝓝 (v:ℂ)) := by
  intro z hz haxis
  have hTc : Continuous (D.slitLeftCornerTarget j) := by unfold slitLeftCornerTarget; fun_prop
  rcases haxis with hzim | hzre
  · have hre : 0 < z.re := by
      apply lt_of_le_of_ne hz.2.1
      intro h
      exact hz.2.2.2 (Complex.ext h.symm hzim)
    have ht : z.re < D.finiteSlitHeight j := (Complex.re_le_norm z).trans_lt (hz.1.trans hheight)
    obtain ⟨x,hx,hval⟩ := D.exists_left_half_gap_slit_preimage j hre ht
    have hTz : D.slitLeftCornerTarget j z = D.finiteQuasimomentumExtension (x:ℂ) := by
      rw [hval]
      apply congrArg (fun w : ℂ => (D.finiteSlitBase j:ℂ)+w)
      apply Complex.ext <;> simp [slitLeftCornerTarget,Complex.mul_re,Complex.mul_im,hzim]
    have hmap : MapsTo (D.slitLeftCornerTarget j) (openQuarterDisk R)
        {w : ℂ | w.re < D.finiteSlitBase j} := by
      intro w hw
      change (D.slitLeftCornerTarget j w).re < D.finiteSlitBase j
      simp only [slitLeftCornerTarget,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
      linarith [hw.2.2]
    refine ⟨x,tendsto_comp_from_within hTc hmap ?_⟩
    rw [hTz]
    exact D.tendsto_actual_inverse_left_half_gap j hx
  · have him : 0 < z.im := by
      apply lt_of_le_of_ne hz.2.2.1
      intro h
      exact hz.2.2.2 (Complex.ext hzre h.symm)
    let v : ℝ := D.finiteSlitBase j-z.im
    have hv : 0 < v := by
      have h := Complex.im_le_norm z
      dsimp only [v]
      linarith [hz.1]
    have hnot := D.ordinary_of_close_to_isolated_base j hsep
      (v:=v) (by dsimp only [v];linarith)
      (by dsimp only [v];rw [sub_sub_cancel_left,abs_neg,abs_of_pos him];exact (Complex.im_le_norm z).trans_lt hz.1)
    have hTz : D.slitLeftCornerTarget j z = (v:ℂ) := by
      apply Complex.ext <;> simp [slitLeftCornerTarget,v,hzre,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
    refine ⟨D.realBoundaryInverse v,tendsto_comp_from_within hTc
      (D.slitLeftCornerTarget_mapsTo j hbase hsep) ?_⟩
    rw [hTz]
    exact D.tendsto_inverse_ordinary_real hv hnot

theorem slitRightCorner_inverse_axis_limits
    (hheight : R < D.finiteSlitHeight j)
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    ∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 →
      ∃ v : ℝ, Tendsto
        (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet ∘ D.slitRightCornerTarget j)
        (𝓝[openQuarterDisk R] z) (𝓝 (v:ℂ)) := by
  intro z hz haxis
  have hTc : Continuous (D.slitRightCornerTarget j) := by unfold slitRightCornerTarget; fun_prop
  rcases haxis with hzim | hzre
  · have hre : 0 < z.re := by
      apply lt_of_le_of_ne hz.2.1
      intro h
      exact hz.2.2.2 (Complex.ext h.symm hzim)
    let v : ℝ := D.finiteSlitBase j+z.re
    have hv : 0 < v := add_pos (D.finiteSlitBase_pos j) hre
    have hnot := D.ordinary_of_close_to_isolated_base j hsep
      (v:=v) (by dsimp only [v];linarith)
      (by dsimp only [v];rw [add_sub_cancel_left,abs_of_pos hre];exact (Complex.re_le_norm z).trans_lt hz.1)
    have hTz : D.slitRightCornerTarget j z = (v:ℂ) := by
      apply Complex.ext <;> simp [slitRightCornerTarget,v,hzim]
    refine ⟨D.realBoundaryInverse v,tendsto_comp_from_within hTc
      (D.slitRightCornerTarget_mapsTo j hsep) ?_⟩
    rw [hTz]
    exact D.tendsto_inverse_ordinary_real hv hnot
  · have him : 0 < z.im := by
      apply lt_of_le_of_ne hz.2.2.1
      intro h
      exact hz.2.2.2 (Complex.ext hzre h.symm)
    have ht : z.im < D.finiteSlitHeight j := (Complex.im_le_norm z).trans_lt (hz.1.trans hheight)
    obtain ⟨x,hx,hval⟩ := D.exists_right_half_gap_slit_preimage j him ht
    have hTz : D.slitRightCornerTarget j z = D.finiteQuasimomentumExtension (x:ℂ) := by
      rw [hval]
      apply congrArg (fun w : ℂ => (D.finiteSlitBase j:ℂ)+w)
      apply Complex.ext <;> simp [slitRightCornerTarget,hzre]
    have hmap : MapsTo (D.slitRightCornerTarget j) (openQuarterDisk R)
        {w : ℂ | D.finiteSlitBase j < w.re} := by
      intro w hw
      change D.finiteSlitBase j < (D.slitRightCornerTarget j w).re
      simp only [slitRightCornerTarget,Complex.add_re,Complex.ofReal_re]
      linarith [hw.2.1]
    refine ⟨x,tendsto_comp_from_within hTc hmap ?_⟩
    rw [hTz]
    exact D.tendsto_actual_inverse_right_half_gap j hx

#print axioms slitLeftCorner_inverse_axis_limits
#print axioms slitRightCorner_inverse_axis_limits

end Cantor.InverseSpectral.Realization.FiniteGapData
