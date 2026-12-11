module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.ExteriorLimits
public import Cantor.InverseSpectral.Comb.LocalStieltjesEndpoints

/-! # The actual corrected finite transition has the required endpoint bound

Real exterior upper limits and the actual origin limit produce a genuine
compact Stieltjes measure for the constructed transition. Positive real
support forces its additive constant nonpositive. Every ordinary real
boundary value beyond the source gaps is therefore at most its source
coordinate. All analytic premises of the generic estimate are discharged.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane MeasureTheory
open Cantor.InverseSpectral.Realization
open scoped Topology

theorem exists_actual_corrected_transition_measure {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N)
    (hsub : G.finiteCombData.domain ⊆ K.finiteCombData.domain)
    (hbase : ∀ k, ∃ j, K.finiteSlitBase k = G.finiteSlitBase j)
    {Y : ℝ} (hY : 0 ≤ Y) (hgapY : ∀ j, G.right j ≤ Y) :
    ∃ (mu : Measure ℝ) (alpha : ℝ), IsFiniteMeasure mu ∧ alpha ≤ 0 ∧
      mu (Icc (0:ℝ) Y)ᶜ = 0 ∧ ∀ z ∈ upperHalfPlaneSet,
        correctedTransition G K z = (alpha:ℂ)+z+resolventTransform mu z := by
  have hGFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hKFd : DifferentiableOn ℂ K.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (K.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hmap : MapsTo G.finiteQuasimomentumExtension upperHalfPlaneSet K.finiteCombData.domain :=
    fun z hz => hsub (G.finiteQuasimomentumExtension_bijOn.mapsTo hz)
  have hFd : DifferentiableOn ℂ (correctedTransition G K) upperHalfPlaneSet :=
    K.finiteCombData.differentiableOn_conformalTransition hKFd K.finiteQuasimomentumExtension_bijOn hGFd hmap
  have hPick : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (correctedTransition G K z).im := by
    intro z hz
    exact le_of_lt (show 0 < (correctedTransition G K z).im from
      K.finiteCombData.conformalTransition_mapsTo K.finiteQuasimomentumExtension_bijOn hmap hz)
  have hnorm : Tendsto (fun z => correctedTransition G K z/z)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1) :=
    K.finiteCombData.tendsto_conformalTransition_div K.continuousOn_finiteQuasimomentumExtension
      K.finiteQuasimomentumExtension_bijOn K.tendsto_finiteExtension_div_sqrt hmap
      G.tendsto_finiteExtension_div_sqrt
  obtain ⟨B,hlim,_⟩ := exists_correctedTransition_real_exterior G K hsub hbase hY hgapY
  obtain ⟨mu,alpha,hmu,hs,hrep⟩ := exists_compact_stieltjes_of_exterior_limits hFd hPick hnorm hlim
  letI : IsFiniteMeasure mu := hmu
  have hleft : mu (Iio (0:ℝ)) = 0 := measure_mono_null (by
    intro t ht hmem
    exact ht.not_ge hmem.1) hs
  have halpha := stieltjes_constant_nonpos_of_origin_limit hrep hleft
    (tendsto_correctedTransition_origin G K hsub)
  exact ⟨mu,alpha,hmu,halpha,hs,hrep⟩

theorem actual_corrected_exterior_endpoint_le {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N)
    (hsub : G.finiteCombData.domain ⊆ K.finiteCombData.domain)
    (hbase : ∀ k, ∃ j, K.finiteSlitBase k = G.finiteSlitBase j)
    {Y X : ℝ} (hY : 0 ≤ Y) (hgapY : ∀ j, G.right j ≤ Y) (hYX : Y < X) :
    K.realBoundaryInverse (G.finiteQuasimomentumExtension (X:ℂ)).re ≤ X := by
  obtain ⟨mu,alpha,hmu,halpha,hs,hrep⟩ :=
    exists_actual_corrected_transition_measure G K hsub hbase hY hgapY
  letI : IsFiniteMeasure mu := hmu
  have hright : mu (Ioi Y) = 0 := measure_mono_null (by
    intro t ht hmem
    exact ht.not_ge hmem.2) hs
  exact stieltjes_local_right_boundary_le hrep halpha hright hYX
    (tendsto_correctedTransition_positive_exterior G K hsub hbase hY hgapY hYX)

#print axioms exists_actual_corrected_transition_measure
#print axioms actual_corrected_exterior_endpoint_le

end Cantor.InverseSpectral.Comb
