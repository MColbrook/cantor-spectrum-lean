module

public import Cantor.InverseSpectral.Comb.Symmetric.MartinAllPlane

/-! # The usable actual all-plane Martin limit for spectra in the positive ray

Every nonreal point and every negative spectral point has its folded
square root inside the actual Pick half-plane. Those points need only
interior Pick convergence. Only nonnegative real spectral points require
the carrier-zero or actual convergent-gap alternatives. Thus no negative
gap or zero-height premise is imposed on the original spectral map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

theorem tendstoLocallyUniformly_finiteMartin_of_nonnegative_endpoint_limits {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) {A : ℂ → ℂ} {G : ℝ}
    (hG : ∀n,(∑j : Fin (k n),((D n).right j-(D n).left j))≤G)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {w : ℂ|0≤w.im})
    (hApos : ∀w∈upperHalfPlaneSet,0<(A w).im)
    (hnegative : ∀x : ℝ,x≤0 → (A (x:ℂ)).re=0)
    (hreal : ∀x : ℝ,0≤x → (A (x:ℂ)).im=0 ∨
      ∃ (a b : ℝ),x∈Ioo a b ∧ ∃n0 : ℕ,∃j : ∀n,Fin (k (n+n0)),
        Tendsto (fun n => (D (n+n0)).left (j n)) atTop (𝓝 a) ∧
        Tendsto (fun n => (D (n+n0)).right (j n)) atTop (𝓝 b)) :
    TendstoLocallyUniformly (fun n => (D n).finiteMartin) (evenImaginaryExtension A) atTop := by
  have hPick := tendstoLocallyUniformly_finitePickLift_of_spectral_convergence D hG hconv hAc
  have hPc := continuousOn_closedPickExtension hAc hnegative
  apply tendstoLocallyUniformly_of_all_moving_limits (continuous_evenImaginaryExtension hAc)
  intro ns hns p z hz
  by_cases hrootpos : 0<(martinRoot p).im
  · have hcont : ContinuousAt (closedPickExtension A) (martinRoot p) :=
      (hPc.mono (fun w hw => (show 0<w.im from hw).le)).continuousAt
        (isOpen_upperHalfPlaneSet.mem_nhds hrootpos)
    have hlim := tendsto_moving_evaluation isOpen_upperHalfPlaneSet
      (locallyUniform_subsequence hPick hns) hrootpos hcont
      ((continuous_martinRoot.tendsto p).comp hz)
    have him := hlim.im
    simpa only [RCLike.im_eq_complex_im,Function.comp_def,closedPick_martinRoot_im,
      ←finiteMartin_eq_pick_martinRoot] using him
  · have hrootzero : (martinRoot p).im=0 :=
      le_antisymm (le_of_not_gt hrootpos) (martinRoot_re_im_nonneg p).2
    have hs := martinRoot_sq p
    have him := congrArg Complex.im hs
    simp only [pow_two,Complex.mul_im,hrootzero,mul_zero,zero_mul,zero_add] at him
    have habs : |p.im|=0 := by
      simpa only [upperFold,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
        Complex.ofReal_re,zero_add] using him.symm
    have hpi : p.im=0 := abs_eq_zero.mp habs
    have hre := congrArg Complex.re hs
    simp only [pow_two,Complex.mul_re,hrootzero,mul_zero,sub_zero,upperFold,
      Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,neg_zero,add_zero] at hre
    have hpnonneg : 0≤p.re := by rw [←hre];exact mul_self_nonneg _
    let x : ℝ := p.re
    have he : p=(x:ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hpi)
    rw [he] at hz ⊢
    rcases hreal x hpnonneg with hzero | ⟨a,b,hx,n0,j,hl,hr⟩
    · have hMzero : evenImaginaryExtension A (x:ℂ)=0 := by
        simpa only [evenImaginaryExtension,upperFold_of_im_nonneg (by simp : 0≤(x:ℂ).im)] using hzero
      simpa only [hMzero] using moving_finiteMartin_zero_of_spectral_convergence D hG hconv hAc
        hnegative hMzero hns hz
    · let q : ℕ → ℕ := fun n => ns n-n0
      have hq : Tendsto q atTop atTop := (tendsto_sub_atTop_nat n0).comp hns
      have hshift : StrictMono (fun n : ℕ => n+n0) := fun i j hij => Nat.add_lt_add_right hij n0
      have htail := locallyUniform_subsequence hconv hshift.tendsto_atTop
      have hAnonneg : 0≤(A (x:ℂ)).im := im_nonneg_on_closed_of_im_pos hAc hApos
        (x:ℂ) (by simp)
      have hlim := moving_finiteMartin_of_endpoint_limits (fun n => D (q n+n0))
        (fun n => j (q n)) (locallyUniform_subsequence htail hq) hAc
        (add_I_ne_zero_and_norm_inv_le_one hAnonneg).1 (hl.comp hq) (hr.comp hq) hx hz
      have hM : evenImaginaryExtension A (x:ℂ)=(A (x:ℂ)).im := by
        rw [evenImaginaryExtension,upperFold_of_im_nonneg (by simp : 0≤(x:ℂ).im)]
      rw [hM]
      apply hlim.congr'
      filter_upwards [hns.eventually_ge_atTop n0] with n hn
      have hindex : q n+n0=ns n := Nat.sub_add_cancel hn
      rw [hindex]

#print axioms tendstoLocallyUniformly_finiteMartin_of_nonnegative_endpoint_limits

end Cantor.InverseSpectral.Comb
