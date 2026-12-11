module

public import Cantor.InverseSpectral.Comb.Symmetric.FiniteMap
public import Cantor.InverseSpectral.Comb.VaryingFinite.ActualLimit

/-! # Genuine kernel convergence for the full symmetric slit domains

Every limiting-domain ball lies in each approximating image. Genuine
bounded inverse normal limits therefore make the limiting image relatively
closed. Every fixed retained slit is omitted eventually, so Hurwitz keeps
it outside the nonconstant limiting image. Connectivity proves that the
actual limit maps onto the whole symmetric slit domain.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem avoids_eventually_omitted_value {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {v : ℂ}
    (hfd : ∀n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (homit : ∀ᶠ n in atTop, ∀z∈upperHalfPlaneSet, f n z ≠ v)
    (hnc : ¬∀z∈upperHalfPlaneSet,F z=v) :
    ∀z∈upperHalfPlaneSet,F z≠v := by
  have hconv := locallyUniform_sub_moving_constant isOpen_upperHalfPlaneSet hf
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v))
  have hnonzero : ¬∀z∈upperHalfPlaneSet,F z-v=0 := by
    intro h
    exact hnc (fun z hz => sub_eq_zero.mp (h z hz))
  have h := hurwitz_forall_ne isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected
    (Eventually.of_forall (fun n => (hfd n).sub_const v)) hconv
    (homit.mono (fun n hn z hz => sub_ne_zero.mpr (hn z hz))).frequently hnonzero
  intro z hz heq
  exact h z hz (sub_eq_zero.mpr heq)

theorem bijOn_limit_of_common_image_domain {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {U : Set ℂ}
    (hfd : ∀n,DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hfi : ∀n,InjOn (f n) upperHalfPlaneSet)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hmap : MapsTo F upperHalfPlaneSet U)
    (hU : IsOpen U) (hUc : IsConnected U)
    (hsurj : ∀n,SurjOn (f n) upperHalfPlaneSet U)
    (hnc : ∀v,¬∀z∈upperHalfPlaneSet,F z=v) :
    BijOn F upperHalfPlaneSet U := by
  have hinj : InjOn F upperHalfPlaneSet :=
    (hurwitz_injOn isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected
      (Eventually.of_forall hfd) hf (Eventually.of_forall hfi).frequently).resolve_right (by
        rintro ⟨v,hv⟩
        exact hnc v hv)
  have hopen : IsOpen (F '' upperHalfPlaneSet) :=
    isOpen_image_of_differentiableOn_of_injOn isOpen_upperHalfPlaneSet hFd hinj
  have hclosed : closure (F '' upperHalfPlaneSet) ∩ U ⊆ F '' upperHalfPlaneSet := by
    intro w hw
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU w hw.2
    obtain ⟨v,hv,hvw⟩ := Metric.mem_closure_iff.mp hw.1 r hr
    obtain ⟨z,hz,rfl⟩ := hv
    exact (ball_subset_limit_image hfd hfi hf hFd hnc hz
      (by simpa only [Metric.mem_ball,dist_comm] using hvw)
      (fun n x hx => hsurj n (hball hx))) (mem_ball_self hr)
  have hmeet : (U ∩ F '' upperHalfPlaneSet).Nonempty :=
    ⟨F I,hmap (by simp),I,by simp,rfl⟩
  have hsub : U ⊆ F '' upperHalfPlaneSet :=
    hUc.isPreconnected.subset_of_closure_inter_subset hopen hmeet hclosed
  exact ⟨hmap,hinj,fun w hw => hsub hw⟩

theorem pick_limit_mapsTo_symmetric {J : Type*} (Q : Comb.Data J)
    {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n)) {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hIm : ∀w∈upperHalfPlaneSet,w.im≤(F w).im)
    (hnc : ∀v,¬∀z∈upperHalfPlaneSet,F z=v)
    (hretain : ∀j,∀ᶠ n in atTop,∃i : Fin (k n),
      (D n).finiteSlitBase i=Q.position j ∧ (D n).finiteSlitHeight i=Q.height j) :
    MapsTo F upperHalfPlaneSet Q.symmetricDomain := by
  intro z hz
  have hi : 0 < (F z).im := hz.trans_le (hIm z hz)
  refine ⟨hi,fun p hp => ?_⟩
  by_contra hn
  have ht : (F z).im ≤ Q.height p.1 := le_of_not_gt hn
  have homit : ∀ᶠ n in atTop,∀w∈upperHalfPlaneSet,(D n).finitePickLift w≠F z := by
    filter_upwards [hretain p.1] with n hn
    obtain ⟨i,hbase,hheight⟩ := hn
    intro w hw heq
    have h := (D n).finitePickLift_mapsTo_symmetric hw
    have he : (F z).re=(D n).finiteCombData.signedPosition (i,p.2) := by
      rw [hp]
      change (if p.2 then Q.position p.1 else -Q.position p.1) =
        (if p.2 then (D n).finiteSlitBase i else -(D n).finiteSlitBase i)
      rw [hbase]
    have hbad := h.2 (i,p.2) (heq ▸ he)
    rw [heq] at hbad
    change (D n).finiteSlitHeight i < (F z).im at hbad
    rw [hheight] at hbad
    exact hbad.not_ge ht
  exact avoids_eventually_omitted_value (fun n => (D n).differentiableOn_finitePickLift)
    hconv homit (hnc (F z)) z hz rfl

theorem bijOn_pick_limit_symmetric {J : Type*} (Q : Comb.Data J)
    {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n)) {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hIm : ∀w∈upperHalfPlaneSet,w.im≤(F w).im)
    (hnc : ∀v,¬∀z∈upperHalfPlaneSet,F z=v)
    (hcover : ∀n,Q.symmetricDomain⊆(D n).finiteCombData.symmetricDomain)
    (hretain : ∀j,∀ᶠ n in atTop,∃i : Fin (k n),
      (D n).finiteSlitBase i=Q.position j ∧ (D n).finiteSlitHeight i=Q.height j) :
    BijOn F upperHalfPlaneSet Q.symmetricDomain := by
  exact bijOn_limit_of_common_image_domain (fun n => (D n).differentiableOn_finitePickLift)
    (fun n => (D n).finitePickLift_injOn) hconv hFd
    (pick_limit_mapsTo_symmetric Q D hconv hIm hnc hretain)
    Q.isOpen_symmetricDomain Q.isConnected_symmetricDomain
    (fun n w hw => (D n).finitePickLift_surjOn_symmetric (hcover n hw)) hnc

#print axioms avoids_eventually_omitted_value
#print axioms bijOn_limit_of_common_image_domain
#print axioms pick_limit_mapsTo_symmetric
#print axioms bijOn_pick_limit_symmetric

end Cantor.InverseSpectral.Comb
