module

public import Cantor.InverseSpectral.Comb.Symmetric.SpectralLimit
public import Cantor.InverseSpectral.Realization.Boundary.CorrectedPrefixBudget

/-! # Growing corrected finite spectra converge to the actual original map

Exact retained slit coordinates imply actual domain inclusion and eventual
retention of every original slit. The physical budget supplies Montel
compactness. All symmetric-image and origin normalization premises are
then derived, so the resulting spectral subsequence converges to the
known actual negative-ray normalized original map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

theorem corrected_prefix_symmetric_cover (Q : Comb.Data ℕ)
    (labels : ∀n,Fin n≃Fin n) (D : ∀n,FiniteGapData n)
    (hbase : ∀n (i : Fin n),(D n).finiteSlitBase i=Q.position ((labels n).symm i).val)
    (hheight : ∀n (i : Fin n),(D n).finiteSlitHeight i=Q.height ((labels n).symm i).val)
    (n : ℕ) : Q.symmetricDomain ⊆ (D n).finiteCombData.symmetricDomain := by
  intro z hz
  refine ⟨hz.1,fun p hp => ?_⟩
  have he : z.re=Q.signedPosition (((labels n).symm p.1).val,p.2) := by
    change z.re=(if p.2 then Q.position _ else -Q.position _)
    change z.re=(if p.2 then (D n).finiteSlitBase p.1 else -(D n).finiteSlitBase p.1) at hp
    rwa [hbase] at hp
  change (D n).finiteSlitHeight p.1 < z.im
  rw [hheight]
  exact hz.2 (((labels n).symm p.1).val,p.2) he

theorem corrected_prefix_eventually_retains (Q : Comb.Data ℕ)
    (labels : ∀n,Fin n≃Fin n) (D : ∀n,FiniteGapData n)
    (hbase : ∀n (i : Fin n),(D n).finiteSlitBase i=Q.position ((labels n).symm i).val)
    (hheight : ∀n (i : Fin n),(D n).finiteSlitHeight i=Q.height ((labels n).symm i).val)
    (j : ℕ) : ∀ᶠ n in atTop,∃i : Fin n,
      (D n).finiteSlitBase i=Q.position j ∧ (D n).finiteSlitHeight i=Q.height j := by
  filter_upwards [eventually_gt_atTop j] with n hn
  let i : Fin n := labels n ⟨j,hn⟩
  refine ⟨i,?_,?_⟩
  · rw [hbase]
    simp [i]
  · rw [hheight]
    simp [i]

theorem exists_actual_corrected_prefix_map_subsequence (Q : Comb.Data ℕ)
    (labels : ∀n,Fin n≃Fin n) (D : ∀n,FiniteGapData n) {A : ℂ → ℂ} {G : ℝ}
    (hbase : ∀n (i : Fin n),(D n).finiteSlitBase i=Q.position ((labels n).symm i).val)
    (hheight : ∀n (i : Fin n),(D n).finiteSlitHeight i=Q.height ((labels n).symm i).val)
    (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
    (hAc : ContinuousOn A {z : ℂ|0≤z.im})
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet Q.domain) (hA0 : A 0=0)
    (hAp : Tendsto A (cobounded ℂ⊓𝓟 {z : ℂ|0≤z.im}) (cobounded ℂ))
    (hAn : Tendsto (fun y : ℝ => A ((-(y^2):ℝ):ℂ)/((y:ℂ)*I)) atTop (𝓝 1)) :
    ∃s : ℕ → ℕ,StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentumExtension)
        A atTop upperHalfPlaneSet := by
  obtain ⟨s,F,hs,hFd,hconv,hIm,hbound,haxis⟩ := exists_actual_infinitePickLift_limit D hG
  have hnc : ∀v,¬∀z∈upperHalfPlaneSet,F z=v := by
    intro v hv
    exact spectralPullback_nonconstant_of_pick_bound hbound v
      (fun z hz => hv _ (spectralPrincipalRoot_re_im_pos hz).2)
  have hcover (n : ℕ) : Q.symmetricDomain ⊆ (D (s n)).finiteCombData.symmetricDomain :=
    corrected_prefix_symmetric_cover Q labels D hbase hheight (s n)
  have hretain (j : ℕ) : ∀ᶠ n in atTop,∃i : Fin (s n),
      (D (s n)).finiteSlitBase i=Q.position j ∧ (D (s n)).finiteSlitHeight i=Q.height j :=
    hs.tendsto_atTop.eventually (corrected_prefix_eventually_retains Q labels D hbase hheight j)
  have hbij := bijOn_pick_limit_symmetric Q (fun n => D (s n)) hFd hconv hIm hnc hcover hretain
  have heq := symmetric_kernel_eq_actual_comb_map Q (fun n => D (s n)) hFd hconv hbij
    hIm hbound haxis hAc hAd hAb hA0 hAp hAn
  have hAconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentumExtension)
      (F ∘ spectralPrincipalRoot) atTop upperHalfPlaneSet := by
    apply (hconv.comp spectralPrincipalRoot (fun z hz => (spectralPrincipalRoot_re_im_pos hz).2)
      differentiableOn_spectralPrincipalRoot.continuousOn).congr
    intro n z hz
    simp only [Function.comp_apply]
    rw [finitePickLift_spectralPrincipalRoot (D (s n)) hz,
      (D (s n)).finiteQuasimomentumExtension_eq hz]
  exact ⟨s,hs,hAconv.congr_right heq⟩

#print axioms corrected_prefix_symmetric_cover
#print axioms corrected_prefix_eventually_retains
#print axioms exists_actual_corrected_prefix_map_subsequence

end Cantor.InverseSpectral.Comb
