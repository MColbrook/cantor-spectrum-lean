module

public import Cantor.InverseSpectral.DirectCauchy.PowerMajorantDifference

/-! # Constructed power majorant from three actual nonreal factors

Two squared-norm majorants and one positive-power majorant give an
explicit smaller-power majorant for the product. Only the actual
nonreal factor bound is needed. Continuity of the actual global
function and harmonic majorant extends the inequality to real gaps.
No global analytic branch is postulated for any individual factor.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace Set
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem three_factor_rpow_le_sum {a b c U V W beta : ℝ}
    (ha0 : 0≤a) (hb0 : 0≤b) (hc0 : 0≤c) (hb : 0<beta) (hb2 : beta≤2)
    (hU0 : 0≤U) (hV0 : 0≤V) (hW0 : 0≤W)
    (ha : a^2≤U) (hb' : b^2≤V) (hc : c^beta≤W) :
    (a*b*c)^(beta/3)≤2+U+V+W := by
  let S : ℝ := 2+U+V+W
  have hS0 : 0≤S := by dsimp only [S];linarith
  have hax : a^beta≤S := by
    have ht := rpow_le_one_add_rpow_of_exponent_le ha0 hb hb2
    have ht' : a^beta≤1+a^2 := by simpa only [Real.rpow_two] using! ht
    calc
      _≤1+a^2 := ht'
      _≤1+U := by simpa only [add_comm] using! (add_le_add_left ha 1)
      _≤S := by dsimp only [S];linarith
  have hbx : b^beta≤S := by
    have ht := rpow_le_one_add_rpow_of_exponent_le hb0 hb hb2
    have ht' : b^beta≤1+b^2 := by simpa only [Real.rpow_two] using! ht
    calc
      _≤1+b^2 := ht'
      _≤1+V := by simpa only [add_comm] using! (add_le_add_left hb' 1)
      _≤S := by dsimp only [S];linarith
  have hcx : c^beta≤S := by dsimp only [S];linarith
  have hp0 : 0≤a*b*c := mul_nonneg (mul_nonneg ha0 hb0) hc0
  have hp : (a*b*c)^beta≤S^3 := by
    rw [Real.mul_rpow (mul_nonneg ha0 hb0) hc0,Real.mul_rpow ha0 hb0]
    have hxy := mul_le_mul hax hbx (Real.rpow_nonneg hb0 beta) hS0
    have hxyz := mul_le_mul hxy hcx (Real.rpow_nonneg hc0 beta) (mul_nonneg hS0 hS0)
    simpa only [pow_succ,pow_zero,one_mul] using hxyz
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg hp0 beta) hp (by norm_num : (0 : ℝ)≤1/3)
  have hl : ((a*b*c)^beta)^(1/3 : ℝ)=(a*b*c)^(beta/3) := by
    rw [←Real.rpow_mul hp0]
    congr 1
    ring
  have hr : (S^3 : ℝ)^(1/3 : ℝ)=S := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hS0]
    norm_num
  rw [hl,hr] at ht
  exact ht

theorem power_majorant_of_nonreal_three_factor_bound {K : Set ℝ}
    {F f g h : ℂ→ℂ} {U V W : ℂ→ℝ} {beta : ℝ}
    (hb : 0<beta) (hb2 : beta≤2)
    (hFc : ∀z∈(realCarrier K)ᶜ,ContinuousAt F z)
    (hU : HarmonicOnNhd U (realCarrier K)ᶜ)
    (hV : HarmonicOnNhd V (realCarrier K)ᶜ)
    (hW : HarmonicOnNhd W (realCarrier K)ᶜ)
    (hU0 : ∀z∈(realCarrier K)ᶜ,0≤U z)
    (hV0 : ∀z∈(realCarrier K)ᶜ,0≤V z)
    (hW0 : ∀z∈(realCarrier K)ᶜ,0≤W z)
    (hf : ∀z : ℂ,z.im≠0 → ‖f z‖^2≤U z)
    (hg : ∀z : ℂ,z.im≠0 → ‖g z‖^2≤V z)
    (hh : ∀z : ℂ,z.im≠0 → ‖h z‖^beta≤W z)
    (hbound : ∀z : ℂ,z.im≠0 → ‖F z‖≤‖f z‖*‖g z‖*‖h z‖) :
    HasPowerHarmonicMajorant K F := by
  let gamma : ℝ := beta/3
  have hgamma : 0<gamma := div_pos hb (by norm_num)
  let S : ℂ→ℝ := fun z=>2+U z+V z+W z
  have hS : HarmonicOnNhd S (realCarrier K)ᶜ := by
    simpa only [S,Pi.add_apply] using! (((harmonicOnNhd_const (2 : ℝ)).add hU).add hV).add hW
  have hnonreal (z : ℂ) (hz : z.im≠0) : ‖F z‖^gamma≤S z := by
    have hzK : z∈(realCarrier K)ᶜ := fun h=>hz h.1
    exact (Real.rpow_le_rpow (norm_nonneg _) (hbound z hz) hgamma.le).trans
      (three_factor_rpow_le_sum (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hb hb2
        (hU0 z hzK) (hV0 z hzK) (hW0 z hzK) (hf z hz) (hg z hz) (hh z hz))
  refine ⟨gamma,hgamma,S,hS,?_,?_⟩
  · intro z hz
    dsimp only [S]
    linarith [hU0 z hz,hV0 z hz,hW0 z hz]
  · intro z hz
    by_cases hzi : z.im=0
    · have hpath : Tendsto (fun y : ℝ=>z+(y : ℂ)*I) (𝓝[>] 0) (𝓝 z) := by
        simpa only [ofReal_zero,zero_mul,add_zero] using
          (((Complex.continuous_ofReal.tendsto 0).mul_const I).const_add z).mono_left nhdsWithin_le_nhds
      have hleft := (((hFc z hz).norm.rpow_const (Or.inr hgamma.le))).tendsto.comp hpath
      have hright := (hS z hz).1.continuousAt.tendsto.comp hpath
      apply le_of_tendsto_of_tendsto hleft hright
      filter_upwards [self_mem_nhdsWithin] with y hy
      apply hnonreal
      have hi : (z+(y : ℂ)*I).im=y := by simp only [add_im,hzi,mul_I_im,ofReal_re,zero_add]
      rw [hi]
      exact ne_of_gt hy
    · exact hnonreal z hzi

#print axioms three_factor_rpow_le_sum
#print axioms power_majorant_of_nonreal_three_factor_bound

end Cantor.InverseSpectral.DirectCauchy
