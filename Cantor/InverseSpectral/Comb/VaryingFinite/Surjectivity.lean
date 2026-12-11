module

public import Cantor.InverseSpectral.Comb.VaryingFinite.LocalInverseLimit
public import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-! # The varying finite-comb limit is genuinely onto the limiting comb

The actual limiting image is open. At every limiting comb point its
closure meets an eventual common image ball. The constructed local
inverse limit fills this entire ball, so the image is relatively closed.
Connectedness of the actual comb then proves surjectivity.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open scoped Topology

theorem limit_image_relatively_closed {N : ℕ}
    (D : ℕ → Comb.Data (Fin N)) (Q : Comb.Data (Fin N))
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hfd : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hbij : ∀ n, BijOn (f n) upperHalfPlaneSet (D n).domain)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, F z = v)
    (hposition : ∀ j, Tendsto (fun n => (D n).position j) atTop (𝓝 (Q.position j)))
    (hheight : ∀ j, Tendsto (fun n => (D n).height j) atTop (𝓝 (Q.height j))) :
    closure (F '' upperHalfPlaneSet) ∩ Q.domain ⊆ F '' upperHalfPlaneSet := by
  intro w hw
  obtain ⟨r,hr,hball⟩ := eventually_ball_subset_finiteComb_domain D Q hposition hheight hw.2
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp hball
  obtain ⟨v,hv,hvw⟩ := Metric.mem_closure_iff.mp hw.1 r hr
  obtain ⟨z0,hz0,rfl⟩ := hv
  have hs : StrictMono (fun n : ℕ => n+n0) := fun a b hab => Nat.add_lt_add_right hab n0
  have hsurj (n : ℕ) : SurjOn (f (n+n0)) upperHalfPlaneSet (ball w r) := by
    intro x hx
    exact (hbij (n+n0)).surjOn (hn0 _ (Nat.le_add_left _ _) hx)
  have hfull := ball_subset_limit_image (fun n => hfd (n+n0))
    (fun n => (hbij (n+n0)).injOn) (locallyUniform_subsequence hf hs.tendsto_atTop)
    hFd hnc hz0 (show F z0 ∈ ball w r from by simpa only [Metric.mem_ball,dist_comm] using hvw) hsurj
  exact hfull (mem_ball_self hr)

theorem bijOn_limit_finiteComb {N : ℕ}
    (D : ℕ → Comb.Data (Fin N)) (Q : Comb.Data (Fin N))
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hfd : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hbij : ∀ n, BijOn (f n) upperHalfPlaneSet (D n).domain)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hinj : InjOn F upperHalfPlaneSet)
    (hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, F z = v)
    (hposition : ∀ j, Tendsto (fun n => (D n).position j) atTop (𝓝 (Q.position j)))
    (hheight : ∀ j, Tendsto (fun n => (D n).height j) atTop (𝓝 (Q.height j)))
    (hpositive : ∀ j, 0 < Q.height j) :
    BijOn F upperHalfPlaneSet Q.domain := by
  have hmap := mapsTo_limit_finiteComb D Q hfd hf (fun n => (hbij n).mapsTo)
    hposition hheight hpositive hnc
  have hopen : IsOpen (F '' upperHalfPlaneSet) :=
    isOpen_image_of_differentiableOn_of_injOn isOpen_upperHalfPlaneSet hFd hinj
  have hmeet : (Q.domain ∩ F '' upperHalfPlaneSet).Nonempty :=
    ⟨F I,hmap (by simp),I,by simp,rfl⟩
  have hsub : Q.domain ⊆ F '' upperHalfPlaneSet :=
    Q.isConnected_domain.isPreconnected.subset_of_closure_inter_subset hopen hmeet
      (limit_image_relatively_closed D Q hfd hbij hf hFd hnc hposition hheight)
  exact ⟨hmap,hinj,fun w hw => hsub hw⟩

#print axioms limit_image_relatively_closed
#print axioms bijOn_limit_finiteComb

end Cantor.InverseSpectral.Comb
