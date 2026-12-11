module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.BandOrder

/-! # Actual expansion of every source spectral band

The inverse has two boundary values at a retained slit base. The
constructed band extension uses its right inverse limit at the left
endpoint and left inverse limit at the right endpoint. Interior boundary
limits are the genuine inverse limits at ordinary real target values.
The local Pick theorem proves expansion without a globally continuous
closed-half-plane transition premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology

theorem actual_corrected_band_expansion {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N)
    (hsub : G.finiteCombData.domain ⊆ K.finiteCombData.domain)
    (hbase : ∀ k, ∃ j, K.finiteSlitBase k = G.finiteSlitBase j)
    {a b : ℝ} (hab : a < b) (ha : 0 ≤ a)
    (hband : ∀ x ∈ Ioo a b, 0 < x ∧ ∀ j, x < G.left j ∨ G.right j < x) :
    K.rightBoundaryInverse (G.finiteQuasimomentumExtension (a:ℂ)).re-a ≤
      K.leftBoundaryInverse (G.finiteQuasimomentumExtension (b:ℂ)).re-b := by
  let r : ℝ → ℝ := fun x => (G.finiteQuasimomentumExtension (x:ℂ)).re
  have hrc : Continuous r := Complex.continuous_re.comp
    (Data.continuous_real_boundary G.continuousOn_finiteQuasimomentumExtension)
  have hrstrict := G.strictMonoOn_finite_real_band hband
  have hapos : 0 ≤ r a := by
    have h := G.monotone_finiteExtension_real_boundary ha
    change (G.finiteQuasimomentumExtension (0:ℂ)).re ≤ r a at h
    simpa only [G.finiteQuasimomentumExtension_zero,Complex.zero_re] using h
  have habr : r a < r b := hrstrict ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hbrpos : 0 < r b := hapos.trans_lt habr
  have hrange (x : ℝ) (hx : x ∈ Ioo a b) : r x ∈ Ioo (r a) (r b) :=
    ⟨hrstrict ⟨le_rfl,hab.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hrstrict (Ioo_subset_Icc_self hx) ⟨hab.le,le_rfl⟩ hx.2⟩
  have hinvc : ContinuousOn K.realBoundaryInverse (Ioo (r a) (r b)) := by
    intro u hu
    exact (K.continuousAt_realBoundaryInverse (hapos.trans_lt hu.1)
      (G.no_retained_base_in_real_band K hbase hab hband hu)).continuousWithinAt
  obtain ⟨B,hBc,hBmid,hBa,hBb⟩ := exists_continuous_band_extension hab hrc.continuousOn rfl rfl hrange
    hinvc (K.tendsto_realInverse_right_value hapos) (K.tendsto_realInverse_left_value hbrpos)
  have hGFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hKFd : DifferentiableOn ℂ K.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (K.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hmap : MapsTo G.finiteQuasimomentumExtension upperHalfPlaneSet K.finiteCombData.domain :=
    fun z hz => hsub (G.finiteQuasimomentumExtension_bijOn.mapsTo hz)
  have hFd : DifferentiableOn ℂ (correctedTransition G K) upperHalfPlaneSet :=
    K.finiteCombData.differentiableOn_conformalTransition hKFd K.finiteQuasimomentumExtension_bijOn hGFd hmap
  have hExpand : ∀ z ∈ upperHalfPlaneSet, z.im ≤ (correctedTransition G K z).im :=
    K.finiteCombData.conformalTransition_im_ge K.continuousOn_finiteQuasimomentumExtension hKFd
      K.finiteQuasimomentumExtension_bijOn K.tendsto_finiteExtension_div_sqrt hGFd hmap
      G.tendsto_finiteExtension_div_sqrt
  have hlim (x : ℝ) (hx : x ∈ Ioo a b) :
      Tendsto (correctedTransition G K) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ)) := by
    have hu : 0 < r x := hapos.trans_lt (hrange x hx).1
    have hnot := G.no_retained_base_in_real_band K hbase hab hband (hrange x hx)
    have hi := K.tendsto_inverse_ordinary_real hu hnot
    have hvalue : G.finiteQuasimomentumExtension (x:ℂ) = (r x:ℂ) :=
      Complex.ext rfl (by simpa using G.finiteExtension_im_zero_real_band hband hx)
    have hsource : Tendsto G.finiteQuasimomentumExtension (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (r x:ℂ)) := by
      rw [← hvalue]
      exact ((G.continuousOn_finiteQuasimomentumExtension (x:ℂ) (by simp)).mono
        (fun z hz => (show 0 < z.im from hz).le)).tendsto
    have hsourceD : Tendsto G.finiteQuasimomentumExtension (𝓝[upperHalfPlaneSet] (x:ℂ))
        (𝓝[K.finiteCombData.domain] (r x:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hsource,?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hmap hz
    have h := hi.comp hsourceD
    have hBx : B x = K.realBoundaryInverse (r x) := hBmid hx
    simpa only [correctedTransition,conformalTransition,← hBx] using h
  have h := local_boundary_interval_expansion hFd hExpand hBc hlim hab.le
  rw [hBa,hBb] at h
  exact h

#print axioms actual_corrected_band_expansion

end Cantor.InverseSpectral.Comb
