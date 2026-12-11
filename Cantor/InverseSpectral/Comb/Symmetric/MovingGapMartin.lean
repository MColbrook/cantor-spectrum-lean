module

public import Cantor.InverseSpectral.Comb.Symmetric.BoundedGapBoundary
public import Cantor.InverseSpectral.Comb.Symmetric.MovingGapPlateau
public import Cantor.InverseSpectral.Comb.VaryingFinite.UniformCornerData

/-! # Arbitrary moving Martin evaluations inside a genuine limiting gap

The actual positive-imaginary reflected spectral maps have bounded
reciprocals on a common full disc. Their Schwarz modulus and the proved
centre convergence control arbitrary moving arguments from both sides
of the real axis. No all-plane convergence premise is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology

theorem moving_finiteMartin_in_common_gap {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) (j : ∀n,Fin (k n)) {A : ℂ → ℂ} {x R : ℝ}
    (hR : 0<R)
    (hball : ∀n,ball (x:ℂ) R⊆{z : ℂ|z.re∈Ioo ((D n).left (j n)) ((D n).right (j n))})
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {z : ℂ|0≤z.im}) (hAne : A (x:ℂ)+I≠0)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 (x:ℂ))) :
    Tendsto (fun n => (D n).finiteMartin (z n)) atTop (𝓝 (A (x:ℂ)).im) := by
  let f : ℕ → ℂ → ℂ := fun n w => ((D n).finiteGapContinuation (j n) w+I)⁻¹
  have hfd (n : ℕ) : DifferentiableOn ℂ (f n) (ball (x:ℂ) R) := by
    apply (((D n).differentiableOn_finiteGapContinuation (j n)).mono (hball n)).add_const I |>.inv
    intro w hw
    exact (add_I_ne_zero_and_norm_inv_le_one (by
      rw [(D n).finiteGapContinuation_im]
      exact (D n).finiteMartin_nonneg _)).1
  have hb (n : ℕ) (w : ℂ) : ‖f n w‖≤1 :=
    (add_I_ne_zero_and_norm_inv_le_one (by
      rw [(D n).finiteGapContinuation_im]
      exact (D n).finiteMartin_nonneg _)).2
  have hcenter : Tendsto (fun n => f n (x:ℂ)) atTop (𝓝 ((A (x:ℂ)+I)⁻¹)) := by
    have h := ((tendsto_boundary_of_common_physical_gap D j hR hball hconv hAc hAne).add_const I).inv₀ hAne
    simpa only [f,finiteGapContinuation_real] using h
  have hbound : ∀ᶠ n in atTop,‖f n (z n)-f n (x:ℂ)‖≤(2/R)*‖z n-(x:ℂ)‖ := by
    filter_upwards [hz.eventually (ball_mem_nhds (x:ℂ) hR)] with n hn
    have hmaps : MapsTo (f n) (ball (x:ℂ) R) (closedBall (f n (x:ℂ)) 2) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb n w,hb n (x:ℂ)])
    simpa only [dist_eq_norm] using Complex.dist_le_div_mul_dist_of_mapsTo_ball (hfd n) hmaps hn
  have hsmall : Tendsto (fun n => (2/R)*‖z n-(x:ℂ)‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using ((hz.sub_const (x:ℂ)).norm).const_mul (2/R)
  have hdiff : Tendsto (fun n => f n (z n)-f n (x:ℂ)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound hsmall
  have hvalue : Tendsto (fun n => f n (z n)) atTop (𝓝 ((A (x:ℂ)+I)⁻¹)) := by
    simpa only [sub_add_cancel,zero_add] using hdiff.add hcenter
  have hfinal := (hvalue.inv₀ (inv_ne_zero hAne)).sub_const I
  have him := hfinal.im
  simpa only [f,inv_inv,add_sub_cancel_right,RCLike.im_eq_complex_im,
    FiniteGapData.finiteGapContinuation_im] using him

theorem moving_finiteMartin_of_endpoint_limits {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) (j : ∀n,Fin (k n)) {A : ℂ → ℂ} {a b x : ℝ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {z : ℂ|0≤z.im}) (hAne : A (x:ℂ)+I≠0)
    (hl : Tendsto (fun n => (D n).left (j n)) atTop (𝓝 a))
    (hr : Tendsto (fun n => (D n).right (j n)) atTop (𝓝 b)) (hx : x∈Ioo a b)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 (x:ℂ))) :
    Tendsto (fun n => (D n).finiteMartin (z n)) atTop (𝓝 (A (x:ℂ)).im) := by
  let R : ℝ := min (x-a) (b-x)/4
  have hR : 0<R := div_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) (by norm_num)
  have hRa : 4*R≤x-a := by dsimp only [R];linarith [min_le_left (x-a) (b-x)]
  have hRb : 4*R≤b-x := by dsimp only [R];linarith [min_le_right (x-a) (b-x)]
  have hevent : ∀ᶠ n in atTop,(D n).left (j n)<x-2*R ∧ x+2*R<(D n).right (j n) :=
    (hl.eventually (gt_mem_nhds (by linarith : a<x-2*R))).and
      (hr.eventually (lt_mem_nhds (by linarith : x+2*R<b)))
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp hevent
  have hshift : StrictMono (fun n : ℕ => n+n0) := fun i j hij => Nat.add_lt_add_right hij n0
  have hball (n : ℕ) : ball (x:ℂ) R⊆
      {w : ℂ|w.re∈Ioo ((D (n+n0)).left (j (n+n0))) ((D (n+n0)).right (j (n+n0)))} := by
    intro w hw
    have hn : ‖w-(x:ℂ)‖<R := by simpa only [mem_ball,dist_eq_norm] using hw
    have hre := abs_le.mp (Complex.abs_re_le_norm (w-(x:ℂ)))
    simp only [Complex.sub_re,Complex.ofReal_re] at hre
    have hends := hn0 (n+n0) (Nat.le_add_left _ _)
    constructor <;> linarith [hre.1,hre.2,hends.1,hends.2]
  apply tendsto_real_of_nat_add_tail n0
  exact moving_finiteMartin_in_common_gap (fun n => D (n+n0)) (fun n => j (n+n0))
    hR hball (locallyUniform_subsequence hconv hshift.tendsto_atTop) hAc hAne
    (hz.comp hshift.tendsto_atTop)

#print axioms moving_finiteMartin_in_common_gap
#print axioms moving_finiteMartin_of_endpoint_limits

end Cantor.InverseSpectral.Comb
