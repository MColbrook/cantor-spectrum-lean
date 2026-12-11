module

public import Cantor.InverseSpectral.Comb.Symmetric.MartinZeroConvergence
public import Cantor.InverseSpectral.Comb.Symmetric.MovingGapMartin

/-! # Actual all-plane locally uniform Martin convergence

Arbitrary moving evaluations converge off the real axis by actual
interior spectral convergence, at zero-height points by the proved Pick
majorant, and inside real gaps by genuine reflected bounded reciprocals.
The sequential characterization of the actual product filter then proves
locally uniform convergence on the whole plane. Corrected homogeneity
or a supplied uniform boundary modulus is not assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators Uniformity

theorem tendstoLocallyUniformly_of_all_moving_limits {f : ℕ → ℂ → ℝ} {F : ℂ → ℝ}
    (hFc : Continuous F)
    (hmove : ∀ (ns : ℕ → ℕ),Tendsto ns atTop atTop → ∀p : ℂ,
      ∀z : ℕ → ℂ,Tendsto z atTop (𝓝 p) →
        Tendsto (fun n => f (ns n) (z n)) atTop (𝓝 (F p))) :
    TendstoLocallyUniformly f F atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro p
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro u hu
  have hns : Tendsto (fun n => (u n).1) atTop atTop := tendsto_fst.comp hu
  have hz : Tendsto (fun n => (u n).2) atTop (𝓝 p) := tendsto_snd.comp hu
  have hm := hmove (fun n => (u n).1) hns p (fun n => (u n).2) hz
  have hF := (hFc.tendsto p).comp hz
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [dist_self,Function.comp_apply] using hF.dist hm

theorem tendstoLocallyUniformly_finiteMartin_of_actual_endpoint_limits {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) {A : ℂ → ℂ} {G : ℝ}
    (hG : ∀n,(∑j : Fin (k n),((D n).right j-(D n).left j))≤G)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {w : ℂ|0≤w.im})
    (hApos : ∀w∈upperHalfPlaneSet,0<(A w).im)
    (hnegative : ∀x : ℝ,x≤0 → (A (x:ℂ)).re=0)
    (hreal : ∀x : ℝ,(A (x:ℂ)).im=0 ∨
      ∃ (a b : ℝ),x∈Ioo a b ∧ ∃n0 : ℕ,∃j : ∀n,Fin (k (n+n0)),
        Tendsto (fun n => (D (n+n0)).left (j n)) atTop (𝓝 a) ∧
        Tendsto (fun n => (D (n+n0)).right (j n)) atTop (𝓝 b)) :
    TendstoLocallyUniformly (fun n => (D n).finiteMartin) (evenImaginaryExtension A) atTop := by
  apply tendstoLocallyUniformly_of_all_moving_limits (continuous_evenImaginaryExtension hAc)
  intro ns hns p z hz
  by_cases hpi : p.im=0
  · let x : ℝ := p.re
    have he : p=(x:ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hpi)
    rw [he] at hz ⊢
    rcases hreal x with hzero | ⟨a,b,hx,n0,j,hl,hr⟩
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
  · have hpfold : upperFold p∈upperHalfPlaneSet := by
      change 0<(upperFold p).im
      simpa only [upperFold,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
        Complex.ofReal_re,zero_add] using abs_pos.mpr hpi
    have hcont : ContinuousAt A (upperFold p) :=
      (hAc.mono (fun w hw => (show 0<w.im from hw).le)).continuousAt
        (isOpen_upperHalfPlaneSet.mem_nhds hpfold)
    have hlim := tendsto_moving_evaluation isOpen_upperHalfPlaneSet
      (locallyUniform_subsequence hconv hns) hpfold hcont ((continuous_upperFold.tendsto p).comp hz)
    simpa only [FiniteGapData.finiteMartin,evenImaginaryExtension,Function.comp_def,
      RCLike.im_eq_complex_im] using hlim.im

#print axioms tendstoLocallyUniformly_of_all_moving_limits
#print axioms tendstoLocallyUniformly_finiteMartin_of_actual_endpoint_limits

end Cantor.InverseSpectral.Comb
