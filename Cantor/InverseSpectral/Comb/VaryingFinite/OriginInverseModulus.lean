module

public import Cantor.InverseSpectral.Comb.VaryingFinite.UniformInverseBound
public import Cantor.InverseSpectral.Comb.VaryingFinite.QuarterClosure
public import Cantor.InverseSpectral.Comb.CorrectedTransition.NegativeInverse

/-! # An actual uniform inverse modulus at the spectral origin

Below every positive slit base, the inverse has genuine ordinary real
and imaginary-axis boundary limits. Its actual origin limit is zero.
Compact-support inverse bounds and quarter-corner reflection therefore
give a quadratic inverse modulus with explicit common constants.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology BigOperators

theorem exists_actual_origin_inverse_modulus {N : ℕ} (D : FiniteGapData N)
    {G S R : ℝ} (hG : (∑ j : Fin N, (D.right j-D.left j)) ≤ G)
    (hS : D.pickSupportRadius ≤ S) (hR : 0 < R)
    (hbase : ∀ j, R < D.finiteSlitBase j) :
    ∀ w ∈ openQuarterDisk R,
      ‖invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet w‖ ≤
        (2*(S+1+R+G/2)^2/(R^2))*‖w‖^2 := by
  let invD := invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet
  let F := extendFrom D.finiteCombData.domain invD
  let C : Set ℂ := {z | ‖z‖ < R ∧ 0 ≤ z.re ∧ 0 ≤ z.im}
  have hG0 : 0 ≤ G := (Finset.sum_nonneg
    (fun j _ => (sub_pos.mpr (D.width_pos j)).le)).trans hG
  have hS0 : 0 < S := D.pickSupportRadius_pos.trans_le hS
  have hsub : openQuarterDisk R ⊆ D.finiteCombData.domain := by
    intro z hz
    exact ⟨hz.2.1,hz.2.2,fun j hj => False.elim
      ((hbase j).not_ge ((hj ▸ Complex.re_le_norm z).trans hz.1.le))⟩
  have hid : DifferentiableOn ℂ invD D.finiteCombData.domain :=
    (DifferentiableOn.invFunOn
      (fun z hz => (D.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
      isOpen_upperHalfPlaneSet D.finiteQuasimomentumExtension_bijOn.injOn).mono
        D.finiteQuasimomentumExtension_bijOn.surjOn
  have hclosure (z : ℂ) (hz : z ∈ C) : z ∈ closure D.finiteCombData.domain := by
    rw [D.finiteCombData.closure_domain]
    exact ⟨hz.2.1,hz.2.2⟩
  have hlimits (z : ℂ) (hz : z ∈ C) :
      ∃ v : ℂ, Tendsto invD (𝓝[D.finiteCombData.domain] z) (𝓝 v) := by
    by_cases hz0 : z = 0
    · exact ⟨0,hz0 ▸ D.tendsto_inverse_comb_origin⟩
    by_cases hre : z.re = 0
    · have heq : z = (z.im:ℂ)*I := Complex.ext (by simp [hre]) (by simp)
      obtain ⟨q,hq,hval,hlim⟩ := D.exists_imaginary_inverse_boundary hz.2.2
      exact ⟨q,heq ▸ hlim⟩
    have hrep : 0 < z.re := lt_of_le_of_ne hz.2.1 (Ne.symm hre)
    by_cases him : z.im = 0
    · have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [him])
      have hnot : ∀ j, z.re ≠ D.finiteSlitBase j := by
        intro j hj
        exact (hbase j).not_ge ((hj ▸ Complex.re_le_norm z).trans hz.1.le)
      exact ⟨D.realBoundaryInverse z.re,heq ▸ D.tendsto_inverse_ordinary_real hrep hnot⟩
    have himp : 0 < z.im := lt_of_le_of_ne hz.2.2 (Ne.symm him)
    have hmem : z ∈ D.finiteCombData.domain := hsub ⟨hz.1,hrep,himp⟩
    exact ⟨invD z,(hid.differentiableAt (D.finiteCombData.isOpen_domain.mem_nhds hmem)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds⟩
  have hFc : ContinuousOn F C := continuousOn_extendFrom hclosure hlimits
  have hEq : EqOn F invD D.finiteCombData.domain :=
    fun z hz => extendFrom_extends hid.continuousOn z hz
  have hF0 : F 0 = 0 := extendFrom_eq (hclosure 0 (by exact ⟨by simpa using hR,le_rfl,le_rfl⟩))
    D.tendsto_inverse_comb_origin
  have hFaxes (z : ℂ) (hz : z ∈ closedQuarterPunctured R)
      (haxis : z.im = 0 ∨ z.re = 0) : (F z).im = 0 := by
    have hzC : z ∈ C := ⟨hz.1,hz.2.1,hz.2.2.1⟩
    rcases haxis with him | hre
    · have hrep : 0 < z.re := by
        apply lt_of_le_of_ne hz.2.1
        intro h
        exact hz.2.2.2 (Complex.ext h.symm him)
      have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [him])
      have hnot : ∀ j, z.re ≠ D.finiteSlitBase j := by
        intro j hj
        exact (hbase j).not_ge ((hj ▸ Complex.re_le_norm z).trans hz.1.le)
      have hval : F z = (D.realBoundaryInverse z.re:ℂ) :=
        extendFrom_eq (hclosure z hzC) (heq ▸ D.tendsto_inverse_ordinary_real hrep hnot)
      rw [hval]
      exact Complex.ofReal_im _
    · have heq : z = (z.im:ℂ)*I := Complex.ext (by simp [hre]) (by simp)
      obtain ⟨q,hq,hval,hlim⟩ := D.exists_imaginary_inverse_boundary hz.2.2.1
      have hval : F z = (q:ℂ) := extendFrom_eq (hclosure z hzC) (heq ▸ hlim)
      rw [hval]
      exact Complex.ofReal_im _
  have hFb (z : ℂ) (hz : z ∈ closedQuarterPunctured R) : ‖F z‖ ≤ (S+1+R+G/2)^2 := by
    have hzC : z ∈ C := ⟨hz.1,hz.2.1,hz.2.2.1⟩
    obtain ⟨v,hv⟩ := hlimits z hzC
    haveI : (𝓝[D.finiteCombData.domain] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclosure z hzC)
    have hval : F z = v := extendFrom_eq (hclosure z hzC) hv
    rw [hval]
    apply le_of_tendsto hv.norm
    have hnorm : ∀ᶠ w in 𝓝[D.finiteCombData.domain] z, ‖w‖ < R :=
      (continuous_norm.tendsto z).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hz.1)
    filter_upwards [self_mem_nhdsWithin,hnorm] with w hw hwn
    have hb := D.norm_actual_inverse_le_of_support_budget hG hS hw
    change ‖invD w‖ ≤ _
    have hlo : 0 ≤ S+1+‖w‖+G/2 := by positivity
    have hhi : S+1+‖w‖+G/2 ≤ S+1+R+G/2 := by linarith
    exact hb.trans (by nlinarith)
  have hlim0 : Tendsto F (𝓝[closedQuarterPunctured R] (0:ℂ)) (𝓝 0) := by
    simpa only [hF0] using ((hFc 0 ⟨by simpa using hR,le_rfl,le_rfl⟩).mono
      (fun (z : ℂ) (hz : z ∈ closedQuarterPunctured R) => ⟨hz.1,hz.2.1,hz.2.2.1⟩)).tendsto
  have hmod := quarter_corner_estimate_of_known_limit hR
    (hFc.mono (fun (z : ℂ) (hz : z ∈ closedQuarterPunctured R) => ⟨hz.1,hz.2.1,hz.2.2.1⟩))
    ((hid.mono hsub).congr (fun z hz => hEq (hsub hz))) hFaxes hFb hlim0
  intro w hw
  have hwc : w ∈ closedQuarterPunctured R := ⟨hw.1,hw.2.1.le,hw.2.2.le,by
    intro h
    simpa only [h,Complex.zero_re,lt_self_iff_false] using hw.2.1⟩
  simpa only [hEq (hsub hw),sub_zero] using hmod w hwc

#print axioms exists_actual_origin_inverse_modulus

end Cantor.InverseSpectral.Realization.FiniteGapData
