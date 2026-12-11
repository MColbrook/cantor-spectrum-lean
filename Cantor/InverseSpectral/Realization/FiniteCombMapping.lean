module

public import Cantor.InverseSpectral.Realization.FiniteCombBoundary
public import Cantor.InverseSpectral.Comb.Connected

/-! # The actual finite spectral map is a biholomorphic comb parametrization

The comb coordinates were constructed from the physical spectral gaps.
The actual map is injective and holomorphic, is continuous on the closed
half-plane, has coefficient one in its square-root asymptotic, and its
entire boundary image was proved. The genuine proper-image criterion now
gives surjectivity onto that exact comb, including the empty gap family.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set UpperHalfPlane

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteQuasimomentumExtension_bijOn :
    BijOn D.finiteQuasimomentumExtension upperHalfPlaneSet D.finiteCombData.domain := by
  have hc : ContinuousOn D.finiteQuasimomentumExtension (closure upperHalfPlaneSet) := by
    simpa only [Complex.closure_setOfPred_lt_im] using D.continuousOn_finiteQuasimomentumExtension
  obtain ⟨z,hz,hmem⟩ := D.exists_finiteExtension_mem_comb
  exact Cantor.Operators.bijOn_of_tendsto_cobounded_boundary_image
    isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected
    (fun w hw => (D.hasDerivAt_finiteQuasimomentumExtension hw).differentiableAt.differentiableWithinAt)
    D.finiteQuasimomentumExtension_injOn hc D.tendsto_finiteExtension_cobounded
    D.finiteCombData.isOpen_domain D.finiteCombData.isConnected_domain.isPreconnected
    D.finiteExtension_frontier_image ⟨_,⟨z,hz,rfl⟩,hmem⟩

theorem finiteQuasimomentum_bijOn :
    BijOn D.finiteQuasimomentum upperHalfPlaneSet D.finiteCombData.domain := by
  refine ⟨?_,D.finiteQuasimomentum_injOn,?_⟩
  · intro z hz
    rw [← D.finiteQuasimomentumExtension_eq hz]
    exact D.finiteQuasimomentumExtension_bijOn.mapsTo hz
  · intro w hw
    obtain ⟨z,hz,hzw⟩ := D.finiteQuasimomentumExtension_bijOn.surjOn hw
    exact ⟨z,hz,by rw [← D.finiteQuasimomentumExtension_eq hz];exact hzw⟩

#print axioms finiteQuasimomentumExtension_bijOn
#print axioms finiteQuasimomentum_bijOn

end Cantor.InverseSpectral.Realization.FiniteGapData
