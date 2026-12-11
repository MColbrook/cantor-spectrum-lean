module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.NegativeInverse

/-! # Actual origin and real exterior limits of the corrected transition

The negative source axis uses the genuine imaginary-axis inverse; the
positive exterior uses the unique ordinary real inverse. The origin
limit is also the genuine inverse-origin limit. No closed extension
across the ambiguous retained slit fibers is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology

variable {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N)
  (hsub : G.finiteCombData.domain ⊆ K.finiteCombData.domain)

include hsub

theorem tendsto_correctedTransition_origin :
    Tendsto (correctedTransition G K) (𝓝[upperHalfPlaneSet] (0:ℂ)) (𝓝 0) := by
  have hsource : Tendsto G.finiteQuasimomentumExtension (𝓝[upperHalfPlaneSet] (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [G.finiteQuasimomentumExtension_zero] using
      ((G.continuousOn_finiteQuasimomentumExtension 0 (by simp)).mono
        (fun z hz => (show 0 < z.im from hz).le)).tendsto
  have hsourceD : Tendsto G.finiteQuasimomentumExtension (𝓝[upperHalfPlaneSet] (0:ℂ))
      (𝓝[K.finiteCombData.domain] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hsource,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hsub (G.finiteQuasimomentumExtension_bijOn.mapsTo hz)
  exact K.tendsto_inverse_comb_origin.comp hsourceD

theorem exists_correctedTransition_negative_limit {x : ℝ} (hx : x < 0) :
    ∃ q : ℝ, q ≤ 0 ∧ Tendsto (correctedTransition G K)
      (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (q:ℂ)) := by
  obtain ⟨t,ht,hval⟩ := G.finiteBoundary_negative_value hx.le
  obtain ⟨q,hq,hqval,hqlim⟩ := K.exists_imaginary_inverse_boundary ht
  have hsource : Tendsto G.finiteQuasimomentumExtension (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 ((t:ℂ)*I)) := by
    rw [← hval,← G.finiteQuasimomentumExtension_ofReal]
    exact ((G.continuousOn_finiteQuasimomentumExtension (x:ℂ) (by simp)).mono
      (fun z hz => (show 0 < z.im from hz).le)).tendsto
  have hsourceD : Tendsto G.finiteQuasimomentumExtension (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝[K.finiteCombData.domain] ((t:ℂ)*I)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hsource,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hsub (G.finiteQuasimomentumExtension_bijOn.mapsTo hz)
  exact ⟨q,hq,hqlim.comp hsourceD⟩

theorem tendsto_correctedTransition_positive_exterior
    (hbase : ∀ k, ∃ j, K.finiteSlitBase k = G.finiteSlitBase j)
    {X x : ℝ} (hX : 0 ≤ X) (hgapX : ∀ j, G.right j ≤ X) (hx : X < x) :
    Tendsto (correctedTransition G K) (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 ((K.realBoundaryInverse (G.finiteQuasimomentumExtension (x:ℂ)).re):ℂ)) := by
  let u : ℝ := (G.finiteQuasimomentumExtension (x:ℂ)).re
  have hxp : 0 < x := hX.trans_lt hx
  have hFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hu : 0 < u := (G.finiteCombData.real_boundary_axes G.continuousOn_finiteQuasimomentumExtension hFd
    G.finiteQuasimomentumExtension_bijOn G.finiteQuasimomentumExtension_zero
    G.tendsto_finiteExtension_cobounded_closed).2 x hxp
  have hnot : ∀ k, u ≠ K.finiteSlitBase k := by
    intro k huk
    obtain ⟨j,hj⟩ := hbase k
    have hmem := (G.finiteExtension_real_fiber j x).mp (huk.trans hj)
    exact hx.not_ge (hmem.2.trans (hgapX j))
  have him : (G.finiteQuasimomentumExtension (x:ℂ)).im = 0 := by
    rw [G.finiteQuasimomentumExtension_ofReal]
    obtain ⟨r,hr,hval⟩ := G.finiteBoundary_band_value hxp.le
      (fun j hj => hj.2.not_ge ((hgapX j).trans hx.le))
    simp only [hval,Complex.ofReal_im]
  have hvalue : G.finiteQuasimomentumExtension (x:ℂ) = (u:ℂ) := Complex.ext rfl him
  have hsource : Tendsto G.finiteQuasimomentumExtension (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (u:ℂ)) := by
    rw [← hvalue]
    exact ((G.continuousOn_finiteQuasimomentumExtension (x:ℂ) (by simp)).mono
      (fun z hz => (show 0 < z.im from hz).le)).tendsto
  have hsourceD : Tendsto G.finiteQuasimomentumExtension (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝[K.finiteCombData.domain] (u:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hsource,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hsub (G.finiteQuasimomentumExtension_bijOn.mapsTo hz)
  exact (K.tendsto_inverse_ordinary_real hu hnot).comp hsourceD

theorem exists_correctedTransition_real_exterior
    (hbase : ∀ k, ∃ j, K.finiteSlitBase k = G.finiteSlitBase j)
    {X : ℝ} (hX : 0 ≤ X) (hgapX : ∀ j, G.right j ≤ X) :
    ∃ B : ℝ → ℝ,
      (∀ x, x < 0 ∨ X < x → Tendsto (correctedTransition G K)
        (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ))) ∧
      (∀ x, X < x → B x = K.realBoundaryInverse (G.finiteQuasimomentumExtension (x:ℂ)).re) := by
  have hex (x : ℝ) : ∃ q : ℝ, x < 0 ∨ X < x →
      Tendsto (correctedTransition G K) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (q:ℂ)) := by
    by_cases hneg : x < 0
    · obtain ⟨q,hq,hlim⟩ := exists_correctedTransition_negative_limit G K hsub hneg
      exact ⟨q,fun _ => hlim⟩
    · by_cases hright : X < x
      · exact ⟨K.realBoundaryInverse (G.finiteQuasimomentumExtension (x:ℂ)).re,
          fun _ => tendsto_correctedTransition_positive_exterior G K hsub hbase hX hgapX hright⟩
      · exact ⟨0,fun h => False.elim (h.elim hneg hright)⟩
  choose B hB using hex
  refine ⟨B,hB,fun x hx => ?_⟩
  exact Complex.ofReal_injective (tendsto_nhds_unique (hB x (Or.inr hx))
    (tendsto_correctedTransition_positive_exterior G K hsub hbase hX hgapX hx))

#print axioms tendsto_correctedTransition_origin
#print axioms exists_correctedTransition_negative_limit
#print axioms tendsto_correctedTransition_positive_exterior
#print axioms exists_correctedTransition_real_exterior

end Cantor.InverseSpectral.Comb
