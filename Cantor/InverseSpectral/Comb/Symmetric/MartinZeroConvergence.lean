module

public import Cantor.InverseSpectral.Comb.Symmetric.MartinVerticalMajorant
public import Cantor.InverseSpectral.Comb.MovingEvaluation

/-! # Actual moving Martin values vanish at every original zero-height point

The positive-height Pick majorant is uniform over all genera. Its
arguments converge inside the genuine half-plane, where actual locally
uniform Pick convergence applies. Sending the fixed auxiliary height to
zero uses only the known continuous closed Pick lift. This also covers
the spectral origin and approaches from arbitrary complex directions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

theorem moving_finiteMartin_zero_of_pick_convergence {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hFc : ContinuousOn F {w : ℂ|0≤w.im}) {p : ℂ}
    (hzero : (F (martinRoot p)).im=0)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun n => (D (ns n)).finiteMartin (z n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hrim := (martinRoot_re_im_nonneg p).2
  have hT : Tendsto (fun eta : ℝ => martinRoot p+(eta:ℂ)*I) (𝓝[>] 0)
      (𝓝[{w : ℂ|0≤w.im}] (martinRoot p)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun eta : ℝ => martinRoot p+(eta:ℂ)*I) := by fun_prop
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with eta heta
      have hetapos : 0<eta := heta
      change 0≤(martinRoot p+(eta:ℂ)*I).im
      simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
      linarith
  have hheight : Tendsto (fun eta : ℝ => (F (martinRoot p+(eta:ℂ)*I)).im)
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((hFc _ hrim).tendsto.comp hT).im
    simpa only [Function.comp_def,RCLike.im_eq_complex_im,hzero] using h
  have hsmall : ∀ᶠ eta : ℝ in 𝓝[>] (0:ℝ), (F (martinRoot p+(eta:ℂ)*I)).im<epsilon/2 :=
    hheight.eventually (gt_mem_nhds (half_pos hepsilon))
  have hpos : ∀ᶠ eta : ℝ in 𝓝[>] (0:ℝ),0<eta := self_mem_nhdsWithin
  obtain ⟨eta,heta,hetabound⟩ := (hpos.and hsmall).exists
  have hw : martinRoot p+(eta:ℂ)*I∈upperHalfPlaneSet := by
    change 0<(martinRoot p+(eta:ℂ)*I).im
    simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
    linarith
  have harg : Tendsto (fun n => martinRoot (z n)+(eta:ℂ)*I) atTop
      (𝓝 (martinRoot p+(eta:ℂ)*I)) :=
    ((continuous_martinRoot.tendsto p).comp hz).add_const ((eta:ℂ)*I)
  have hFopen : ContinuousOn F upperHalfPlaneSet := hFc.mono
    (fun w hw => (show 0<w.im from hw).le)
  have hFcont : ContinuousAt F (martinRoot p+(eta:ℂ)*I) :=
    hFopen.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have hvalue := tendsto_moving_evaluation isOpen_upperHalfPlaneSet
    (locallyUniform_subsequence hconv hns) hw hFcont harg
  have hevent : ∀ᶠ n in atTop,
      ((D (ns n)).finitePickLift (martinRoot (z n)+(eta:ℂ)*I)).im<epsilon :=
    hvalue.im.eventually (gt_mem_nhds (by linarith :
      (F (martinRoot p+(eta:ℂ)*I)).im<epsilon))
  filter_upwards [hevent] with n hn
  have hle := finiteMartin_le_shifted_pick (D (ns n)) (z n) heta.le
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg ((D (ns n)).finiteMartin_nonneg _)] using hle.trans_lt hn

theorem closedPick_martinRoot_im (A : ℂ → ℂ) (z : ℂ) :
    (closedPickExtension A (martinRoot z)).im=evenImaginaryExtension A z := by
  rw [closedPickExtension_of_re_nonneg A (martinRoot_re_im_nonneg z).1,martinRoot_sq]
  rfl

theorem moving_finiteMartin_zero_of_spectral_convergence {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) {A : ℂ → ℂ} {G : ℝ}
    (hG : ∀n,(∑j : Fin (k n),((D n).right j-(D n).left j))≤G)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {w : ℂ|0≤w.im})
    (hnegative : ∀x : ℝ,x≤0 → (A (x:ℂ)).re=0)
    {p : ℂ} (hzero : evenImaginaryExtension A p=0)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun n => (D (ns n)).finiteMartin (z n)) atTop (𝓝 0) := by
  apply moving_finiteMartin_zero_of_pick_convergence D
    (tendstoLocallyUniformly_finitePickLift_of_spectral_convergence D hG hconv hAc)
    (continuousOn_closedPickExtension hAc hnegative) _ hns hz
  simpa only [closedPick_martinRoot_im] using hzero

#print axioms moving_finiteMartin_zero_of_pick_convergence
#print axioms closedPick_martinRoot_im
#print axioms moving_finiteMartin_zero_of_spectral_convergence

end Cantor.InverseSpectral.Comb
