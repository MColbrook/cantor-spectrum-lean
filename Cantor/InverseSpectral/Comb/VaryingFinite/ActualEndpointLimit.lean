module

public import Cantor.InverseSpectral.Comb.VaryingFinite.EndpointConvergence
public import Cantor.InverseSpectral.Comb.VaryingFinite.UniformCornerData

/-! # Actual endpoint convergence with all common-corner data discharged

The only geometric inputs are the actual finite slit coordinate limits
and a uniform physical gap budget. Common radii, support bounds, inverse
side limits, corner values and endpoint convergence are all derived.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem tendsto_actual_physical_endpoint {N : ℕ}
    (D : ℕ → FiniteGapData N) (K : FiniteGapData N) (rightSide : Bool) (j : Fin N) {G : ℝ}
    (hG : ∀ n, (∑ k : Fin N, ((D n).right k-(D n).left k)) ≤ G)
    (hposition : ∀ k, Tendsto (fun n => (D n).finiteSlitBase k) atTop (𝓝 (K.finiteSlitBase k)))
    (hheight : ∀ k, Tendsto (fun n => (D n).finiteSlitHeight k) atTop (𝓝 (K.finiteSlitHeight k)))
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension)
      K.finiteQuasimomentumExtension atTop upperHalfPlaneSet) :
    Tendsto (fun n => (D n).slitPhysicalEndpoint rightSide j) atTop
      (𝓝 (K.slitPhysicalEndpoint rightSide j)) := by
  obtain ⟨R,S,U,hR,hKb,hKh,hKs,n0,hdata⟩ :=
    exists_actual_uniform_corner_data D K j hG hposition (hheight j)
  have hs : StrictMono (fun n : ℕ => n+n0) := fun a b hab => Nat.add_lt_add_right hab n0
  apply tendsto_real_of_nat_add_tail n0
  apply FiniteGapData.tendsto_physical_endpoint_of_uniform_corner_data
    (fun n => D (n+n0)) K rightSide j hR (fun n => hG (n+n0))
    (fun n => (hdata _ (Nat.le_add_left _ _)).1)
    (fun n => (hdata _ (Nat.le_add_left _ _)).2.1)
    (fun n => (hdata _ (Nat.le_add_left _ _)).2.2.1)
    (fun n => (hdata _ (Nat.le_add_left _ _)).2.2.2.1)
    (fun n => (hdata _ (Nat.le_add_left _ _)).2.2.2.2)
    hKb hKh hKs ((hposition j).comp hs.tendsto_atTop)
    (locallyUniform_subsequence hconv hs.tendsto_atTop)

theorem tendsto_actual_left_right_endpoints {N : ℕ}
    (D : ℕ → FiniteGapData N) (K : FiniteGapData N) {G : ℝ}
    (hG : ∀ n, (∑ k : Fin N, ((D n).right k-(D n).left k)) ≤ G)
    (hposition : ∀ k, Tendsto (fun n => (D n).finiteSlitBase k) atTop (𝓝 (K.finiteSlitBase k)))
    (hheight : ∀ k, Tendsto (fun n => (D n).finiteSlitHeight k) atTop (𝓝 (K.finiteSlitHeight k)))
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension)
      K.finiteQuasimomentumExtension atTop upperHalfPlaneSet) :
    (∀ j, Tendsto (fun n => (D n).left j) atTop (𝓝 (K.left j))) ∧
      (∀ j, Tendsto (fun n => (D n).right j) atTop (𝓝 (K.right j))) := by
  constructor
  · intro j
    simpa only [FiniteGapData.slitPhysicalEndpoint,Bool.false_eq_true,if_false] using
      tendsto_actual_physical_endpoint D K false j hG hposition hheight hconv
  · intro j
    simpa only [FiniteGapData.slitPhysicalEndpoint,if_true] using
      tendsto_actual_physical_endpoint D K true j hG hposition hheight hconv

#print axioms tendsto_actual_physical_endpoint
#print axioms tendsto_actual_left_right_endpoints

end Cantor.InverseSpectral.Comb
