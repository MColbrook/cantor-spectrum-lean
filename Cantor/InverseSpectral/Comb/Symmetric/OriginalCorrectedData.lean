module

public import Cantor.InverseSpectral.Comb.Symmetric.OriginalSlitAccess
public import Cantor.InverseSpectral.Realization.Boundary.OriginalCorrectedPrefixes

/-! # The complete genuine corrected approximation data retained for the inverse theorem

This bundle records actual spectral maps and finite physical spectra.
Its existence is proved separately from the original manuscript inputs.
No field is advertised as an additional hypothesis of that existence
theorem. Original prefix witnesses are retained for the actual harmonic
coordinate and Abel-map constructions.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

structure OriginalCorrectedData (E : Set ℝ) where
  enumeration : ℕ≃ComplementaryGap E
  densityConstant : ℝ
  densityConstant_pos : 0<densityConstant
  densityConstant_le_one : densityConstant≤1
  density : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (densityConstant*r)≤volume (E∩Ioo (x-r) (x+r))
  original : ∀n,FiniteGapData n
  labels : ∀n,Fin n≃Fin n
  original_left : ∀n (j : Fin n),(original n).left (labels n j)=(enumeration j.val).left
  original_right : ∀n (j : Fin n),(original n).right (labels n j)=(enumeration j.val).right
  original_budget : ∀n,(∑j : Fin n,((original n).right j-(original n).left j))≤
    ∑'g : ComplementaryGap E,g.width
  original_subsequence : ℕ → ℕ
  original_subsequence_strictMono : StrictMono original_subsequence
  theta : ℂ → ℂ
  theta_holomorphic : DifferentiableOn ℂ theta upperHalfPlaneSet
  theta_injective : InjOn theta upperHalfPlaneSet
  theta_convergence : TendstoLocallyUniformlyOn
    (fun n => (original (original_subsequence n)).finiteQuasimomentum) theta atTop upperHalfPlaneSet
  critical : ℕ → ℝ
  critical_in_gap : ∀j,critical j∈Ioo (enumeration j).left (enumeration j).right
  critical_convergence : ∀j,Tendsto (fun n => extendedCriticalRoot original labels
    (fun i => (enumeration i).left) (original_subsequence n) j) atTop (𝓝 (critical j))
  spectralMap : ℂ → ℂ
  spectralMap_eq : spectralMap=spectralLimitExtension theta
  spectralMap_continuous : ContinuousOn spectralMap {z : ℂ|0≤z.im}
  spectralMap_holomorphic : DifferentiableOn ℂ spectralMap upperHalfPlaneSet
  comb : Comb.Data ℕ
  spectralMap_bijective : BijOn spectralMap upperHalfPlaneSet comb.domain
  spectralMap_zero : spectralMap 0=0
  spectralMap_negative : ∀x : ℝ,x≤0 → (spectralMap (x:ℂ)).re=0
  spectralMap_real_order : Monotone (fun x : ℝ => (spectralMap (x:ℂ)).re)
  spectralMap_zero_on_carrier : ∀x∈E,(spectralMap (x:ℂ)).im=0
  position : ∀j,comb.position j=(spectralMap (critical j:ℂ)).re
  height : ∀j,comb.height j=(spectralMap (critical j:ℂ)).im
  height_pos : ∀j,0<comb.height j
  corrected : ∀n,FiniteGapData n
  corrected_position : ∀n (i : Fin n),(corrected n).finiteSlitBase i=
    comb.position ((labels n).symm i).val
  corrected_height : ∀n (i : Fin n),(corrected n).finiteSlitHeight i=
    comb.height ((labels n).symm i).val
  corrected_budget : ∀n,(∑j : Fin n,((corrected n).right j-(corrected n).left j))≤
    ∑'g : ComplementaryGap E,g.width
  corrected_subsequence : ℕ → ℕ
  corrected_subsequence_strictMono : StrictMono corrected_subsequence
  corrected_map_convergence : TendstoLocallyUniformlyOn
    (fun n => (corrected (corrected_subsequence n)).finiteQuasimomentumExtension)
      spectralMap atTop upperHalfPlaneSet
  corrected_endpoint_convergence : ∀j : ℕ,∃n0 : ℕ,∃i : ∀n,Fin (corrected_subsequence (n+n0)),
    Tendsto (fun n => (corrected (corrected_subsequence (n+n0))).left (i n)) atTop
      (𝓝 (enumeration j).left) ∧
    Tendsto (fun n => (corrected (corrected_subsequence (n+n0))).right (i n)) atTop
      (𝓝 (enumeration j).right)
  corrected_martin_convergence : TendstoLocallyUniformly
    (fun n => (corrected (corrected_subsequence n)).finiteMartin) (infiniteMartin original) atTop

end Cantor.InverseSpectral.Comb
