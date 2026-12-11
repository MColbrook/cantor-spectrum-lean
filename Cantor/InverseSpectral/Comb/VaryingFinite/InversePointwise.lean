module

public import Cantor.InverseSpectral.Comb.VaryingFinite.ActualLimit

/-! # Genuine inverse convergence on the whole limiting comb

Actual surjectivity of the limiting map supplies a source point. The
previous Hurwitz inverse theorem then proves convergence to the actual
limiting inverse at every point of the limiting comb.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Function TauCeti UpperHalfPlane
open scoped Topology

theorem tendsto_inverse_on_limit_comb {N : ℕ}
    (D : ℕ → Realization.FiniteGapData N) (Q : Comb.Data (Fin N)) {A : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension)
      A atTop upperHalfPlaneSet)
    (hAU : BijOn A upperHalfPlaneSet Q.domain)
    (hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, A z = v) {w : ℂ} (hw : w ∈ Q.domain) :
    Tendsto (fun n => invFunOn (D n).finiteQuasimomentumExtension upperHalfPlaneSet w) atTop
      (𝓝 (invFunOn A upperHalfPlaneSet w)) := by
  obtain ⟨z,hz,hzw⟩ := hAU.surjOn hw
  have h := tendsto_inverse_at_limit_image
    (fun n z hz => ((D n).hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
    (fun n => (D n).finiteQuasimomentumExtension_bijOn.injOn) hconv hnc hz
  rw [← hzw]
  simpa only [hAU.injOn.leftInvOn_invFunOn hz] using h

#print axioms tendsto_inverse_on_limit_comb

end Cantor.InverseSpectral.Comb
