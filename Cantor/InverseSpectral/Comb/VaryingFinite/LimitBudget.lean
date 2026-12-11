module

public import Cantor.InverseSpectral.Comb.VaryingFinite.ActualEndpointLimit
public import Cantor.InverseSpectral.Comb.VaryingFinite.PhysicalIdentification

/-! # The complete physical gap budget survives the actual varying-comb limit

The actual left and right physical endpoints converge, so their finite
width sum converges and retains the original budget. All endpoint
continuity and origin-normalization premises of this passage have been
proved from actual slit coordinate convergence and physical budgets.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem actual_limit_gap_width_budget {N : ℕ}
    (D : ℕ → FiniteGapData N) (K : FiniteGapData N) {G : ℝ}
    (hG : ∀ n, (∑ k : Fin N, ((D n).right k-(D n).left k)) ≤ G)
    (hposition : ∀ k, Tendsto (fun n => (D n).finiteSlitBase k) atTop (𝓝 (K.finiteSlitBase k)))
    (hheight : ∀ k, Tendsto (fun n => (D n).finiteSlitHeight k) atTop (𝓝 (K.finiteSlitHeight k)))
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension)
      K.finiteQuasimomentumExtension atTop upperHalfPlaneSet) :
    (∑ k : Fin N, (K.right k-K.left k)) ≤ G := by
  obtain ⟨hleft,hright⟩ := tendsto_actual_left_right_endpoints D K hG hposition hheight hconv
  have hsum : Tendsto (fun n => ∑ k : Fin N, ((D n).right k-(D n).left k)) atTop
      (𝓝 (∑ k : Fin N, (K.right k-K.left k))) :=
    tendsto_finsetSum _ (fun k _ => (hright k).sub (hleft k))
  exact le_of_tendsto hsum (Eventually.of_forall hG)

theorem exists_actual_finite_comb_with_budget_from_varying_sources {N : ℕ}
    (D : ℕ → FiniteGapData N) (Q : Comb.Data (Fin N)) {G : ℝ}
    (hG : ∀ n, (∑ k : Fin N, ((D n).right k-(D n).left k)) ≤ G)
    (hposition : ∀ k, Tendsto (fun n => (D n).finiteSlitBase k) atTop (𝓝 (Q.position k)))
    (hheight : ∀ k, Tendsto (fun n => (D n).finiteSlitHeight k) atTop (𝓝 (Q.height k)))
    (hpositive : ∀ k, 0 < Q.height k) :
    ∃ K : FiniteGapData N,
      (∀ k, K.finiteSlitBase k = Q.position k) ∧
      (∀ k, K.finiteSlitHeight k = Q.height k) ∧
      BijOn K.finiteQuasimomentumExtension upperHalfPlaneSet Q.domain ∧
      (∑ k : Fin N, (K.right k-K.left k)) ≤ G := by
  have hstrict : StrictMono Q.position := by
    intro i j hij
    have hle : Q.position i ≤ Q.position j :=
      le_of_tendsto_of_tendsto (hposition i) (hposition j)
        (Eventually.of_forall (fun n => ((D n).finiteSlitBase_strictMono hij).le))
    exact lt_of_le_of_ne hle (fun h => hij.ne (Q.position_injective h))
  obtain ⟨K,hKb,hKh,hKU⟩ := Q.exists_actual_finite_gap_data hstrict hpositive
  obtain ⟨s,F,hs,hFd,hFconv,hAconv,hAd,hAU,hbound,hIm,haxis⟩ :=
    exists_actual_varying_finite_comb_limit D Q hG hposition hheight hpositive
  have hEq := actual_varying_limit_eq_finite_map (fun n => D (s n)) Q K
    (fun n => hG (s n)) (fun k => (hposition k).comp hs.tendsto_atTop)
    hFd hAconv hAU hbound hKU
  have hconvK := hAconv.congr_right hEq
  refine ⟨K,hKb,hKh,hKU,actual_limit_gap_width_budget (fun n => D (s n)) K
    (fun n => hG (s n)) ?_ ?_ hconvK⟩
  · intro k
    rw [hKb k]
    exact (hposition k).comp hs.tendsto_atTop
  · intro k
    rw [hKh k]
    exact (hheight k).comp hs.tendsto_atTop

#print axioms actual_limit_gap_width_budget
#print axioms exists_actual_finite_comb_with_budget_from_varying_sources

end Cantor.InverseSpectral.Comb
