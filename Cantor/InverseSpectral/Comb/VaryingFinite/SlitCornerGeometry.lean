module

public import Cantor.InverseSpectral.Comb.VaryingFinite.QuarterAxisExtension
public import Cantor.InverseSpectral.Comb.VaryingFinite.SlitAxisPreimages

/-! # Actual isolated quarter neighborhoods of a finite slit base -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open scoped Topology

theorem tendsto_comp_from_within {f T : ℂ → ℂ} {s t : Set ℂ} {z v : ℂ}
    (hTc : Continuous T) (hmap : MapsTo T s t)
    (hlim : Tendsto f (𝓝[t] (T z)) (𝓝 v)) :
    Tendsto (f ∘ T) (𝓝[s] z) (𝓝 v) := by
  apply hlim.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(hTc.tendsto z).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact hmap hw

theorem quarter_axis_extension_value {f F : ℂ → ℂ} {R : ℝ} {z v : ℂ}
    (hFc : ContinuousOn F (closedQuarterPunctured R))
    (heq : EqOn F f (openQuarterDisk R)) (hz : z ∈ closedQuarterPunctured R)
    (hlim : Tendsto f (𝓝[openQuarterDisk R] z) (𝓝 v)) : F z = v := by
  haveI : (𝓝[openQuarterDisk R] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_openQuarterDisk hz.1 hz.2.1 hz.2.2.1)
  have hsub : openQuarterDisk R ⊆ closedQuarterPunctured R := by
    intro w hw
    exact ⟨hw.1,hw.2.1.le,hw.2.2.le,by intro h;simpa only [h,Complex.zero_re,lt_self_iff_false] using hw.2.1⟩
  have h := ((hFc z hz).mono hsub).tendsto.congr'
    (show F =ᶠ[𝓝[openQuarterDisk R] z] f from by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact heq hw)
  exact tendsto_nhds_unique h hlim

end Cantor.InverseSpectral.Comb

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N) (j : Fin N) {R : ℝ}

def slitLeftCornerTarget (z : ℂ) : ℂ := (D.finiteSlitBase j:ℂ)+I*z
def slitRightCornerTarget (z : ℂ) : ℂ := (D.finiteSlitBase j:ℂ)+z

theorem ordinary_of_close_to_isolated_base
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|)
    {v : ℝ} (hv : v ≠ D.finiteSlitBase j) (hclose : |v-D.finiteSlitBase j| < R) :
    ∀ k, v ≠ D.finiteSlitBase k := by
  intro k hk
  by_cases hkj : k = j
  · exact hv (hkj ▸ hk)
  · have h := hsep k hkj
    rw [← hk] at h
    exact h.not_ge hclose.le

theorem slitLeftCornerTarget_mapsTo
    (hbase : R < D.finiteSlitBase j)
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    MapsTo (D.slitLeftCornerTarget j) (openQuarterDisk R) D.finiteCombData.domain := by
  intro z hz
  have hzim : z.im ≤ ‖z‖ := Complex.im_le_norm z
  have hre : 0 < (D.slitLeftCornerTarget j z).re := by
    simp only [slitLeftCornerTarget,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,zero_mul,one_mul,zero_sub]
    linarith [hz.1]
  have him : 0 < (D.slitLeftCornerTarget j z).im := by simpa [slitLeftCornerTarget] using hz.2.1
  refine ⟨hre,him,fun k hk => False.elim ?_⟩
  change (D.slitLeftCornerTarget j z).re = D.finiteSlitBase k at hk
  have heq : D.finiteSlitBase k-D.finiteSlitBase j = -z.im := by
    simp only [slitLeftCornerTarget,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at hk
    linarith
  by_cases hkj : k = j
  · rw [hkj,sub_self] at heq
    linarith [hz.2.2]
  · have h := hsep k hkj
    rw [heq,abs_neg,abs_of_pos hz.2.2] at h
    linarith [hz.1]

theorem slitRightCornerTarget_mapsTo
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    MapsTo (D.slitRightCornerTarget j) (openQuarterDisk R) D.finiteCombData.domain := by
  intro z hz
  have hzre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hre : 0 < (D.slitRightCornerTarget j z).re := by
    simpa only [slitRightCornerTarget,Complex.add_re,Complex.ofReal_re] using
      add_pos (D.finiteSlitBase_pos j) hz.2.1
  have him : 0 < (D.slitRightCornerTarget j z).im := by simpa [slitRightCornerTarget] using hz.2.2
  refine ⟨hre,him,fun k hk => False.elim ?_⟩
  change (D.slitRightCornerTarget j z).re = D.finiteSlitBase k at hk
  have heq : D.finiteSlitBase k-D.finiteSlitBase j = z.re := by
    simp only [slitRightCornerTarget,Complex.add_re,Complex.ofReal_re] at hk
    linarith [hz.1]
  by_cases hkj : k = j
  · rw [hkj,sub_self] at heq
    linarith [hz.2.1]
  · have h := hsep k hkj
    rw [heq,abs_of_pos hz.2.1] at h
    linarith [hz.1]

#print axioms Cantor.InverseSpectral.Comb.tendsto_comp_from_within
#print axioms Cantor.InverseSpectral.Comb.quarter_axis_extension_value
#print axioms slitLeftCornerTarget_mapsTo
#print axioms slitRightCornerTarget_mapsTo
#print axioms ordinary_of_close_to_isolated_base

end Cantor.InverseSpectral.Realization.FiniteGapData
