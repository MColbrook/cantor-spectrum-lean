module

public import Cantor.InverseSpectral.Comb.VaryingFinite.InverseAtImage
public import Cantor.InverseSpectral.Comb.RiemannMaps
public import Cantor.InverseSpectral.Comb.KernelSubsequence
import all TauCeti.Analysis.Complex.Conformal.ExtremalFamily

/-! # Local inverse normal limits prove genuine local surjectivity

On a fixed target ball contained in all actual images, actual inverses
are mapped into the unit disc by a genuine half-plane chart. One known
limiting preimage anchors the normal limit inside the disc. Passing the
actual inverse identities through this noncollapsed limit shows that
the whole target ball is in the limiting image.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open scoped Topology

theorem ball_subset_limit_image {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hfd : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hinj : ∀ n, InjOn (f n) upperHalfPlaneSet)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, F z = v)
    {w z0 : ℂ} {r : ℝ} (hz0 : z0 ∈ upperHalfPlaneSet)
    (hanchor : F z0 ∈ ball w r)
    (hsurj : ∀ n, SurjOn (f n) upperHalfPlaneSet (ball w r)) :
    ball w r ⊆ F '' upperHalfPlaneSet := by
  letI : ContractibleSpace upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).contractibleSpace ⟨z0,hz0⟩
  have hsim : IsSimplyConnected upperHalfPlaneSet := by
    change SimplyConnectedSpace upperHalfPlaneSet
    infer_instance
  obtain ⟨R,hR⟩ := exists_isNormalizedRiemannMapOn isOpen_upperHalfPlaneSet hsim
    (by intro h; have h0 : (0:ℂ) ∈ upperHalfPlaneSet := h.symm ▸ mem_univ 0
        exact (lt_irrefl (0:ℝ)) h0) hz0
  let g : ℕ → ℂ → ℂ := fun n => R ∘ invFunOn (f n) upperHalfPlaneSet
  have hgd (n : ℕ) : DifferentiableOn ℂ (g n) (ball w r) :=
    hR.differentiableOn.comp
      ((DifferentiableOn.invFunOn (hfd n) isOpen_upperHalfPlaneSet (hinj n)).mono (hsurj n))
      (hsurj n).mapsTo_invFunOn
  have hgm (n : ℕ) : MapsTo (g n) (ball w r) (ball 0 1) :=
    hR.mapsTo.comp (hsurj n).mapsTo_invFunOn
  have hb : IsLocallyBoundedOn g (ball w r) :=
    isLocallyBoundedOn_of_forall_norm_le (fun n z hz =>
      (by simpa only [Metric.mem_ball,dist_zero_right] using hgm n hz : ‖g n z‖ < 1).le)
  obtain ⟨s,G,hs,hGd,hconv⟩ := montel isOpen_ball hgd hb
  have hzero : G (F z0) = 0 := by
    have hi := (tendsto_inverse_at_limit_image hfd hinj hf hnc hz0).comp hs.tendsto_atTop
    have hRc : ContinuousAt R z0 :=
      (hR.differentiableOn.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz0)).continuousAt
    have hlim := hRc.tendsto.comp hi
    rw [hR.map_base] at hlim
    exact tendsto_nhds_unique (hconv.tendsto_at hanchor) hlim
  have hnorm : ∀ z ∈ ball w r, ‖G z‖ ≤ 1 := by
    intro z hz
    exact le_of_tendsto (hconv.tendsto_at hz).norm
      (Eventually.of_forall (fun n =>
        (by simpa only [Metric.mem_ball,dist_zero_right] using hgm (s n) hz : ‖g (s n) z‖ < 1).le))
  have hGm : MapsTo G (ball w r) (ball 0 1) :=
    mapsTo_ball_of_forall_norm_le_one isOpen_ball (convex_ball w r).isPreconnected
      hGd hnorm hanchor hzero
  intro v hv
  let u : ℕ → ℂ := fun n => invFunOn (f (s n)) upperHalfPlaneSet v
  let target : ℂ := invFunOn R upperHalfPlaneSet (G v)
  have ht : target ∈ upperHalfPlaneSet := hR.surjOn.mapsTo_invFunOn (hGm hv)
  have hRi : ContinuousAt (invFunOn R upperHalfPlaneSet) (G v) :=
    (((DifferentiableOn.invFunOn hR.differentiableOn isOpen_upperHalfPlaneSet hR.injOn).mono
      hR.surjOn).differentiableAt (isOpen_ball.mem_nhds (hGm hv))).continuousAt
  have hu : Tendsto u atTop (𝓝 target) := by
    have h := hRi.tendsto.comp (hconv.tendsto_at hv)
    apply h.congr'
    exact Eventually.of_forall (fun n => hR.injOn.leftInvOn_invFunOn
      ((hsurj (s n)).mapsTo_invFunOn hv))
  have hfsub := locallyUniform_subsequence hf hs.tendsto_atTop
  have hlim := tendsto_moving_evaluation isOpen_upperHalfPlaneSet hfsub ht
    ((hFd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds ht)).continuousAt) hu
  have hid : ∀ n, f (s n) (u n) = v :=
    fun n => (hsurj (s n)).rightInvOn_invFunOn hv
  exact ⟨target,ht,tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hid n).symm)))⟩

#print axioms ball_subset_limit_image

end Cantor.InverseSpectral.Comb
