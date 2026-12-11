module

public import Cantor.InverseSpectral.InfiniteAbel.InfiniteCoordinates
public import Cantor.InverseSpectral.InfiniteAbel.BoundedDirichletUniqueness

/-! # Uniqueness of the actual bounded infinite harmonic coordinates

Original homogeneity supplies a literal bounded positive-Lebesgue piece
of boundary. The proved logarithmic-barrier uniqueness then identifies
any two continuous bounded harmonic functions with the actual same
spectral step data. This is Dirichlet uniqueness, not the stronger DCT
or injectivity of the infinite divisor-to-character Abel map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem bounded_harmonic_eq_of_same_homogeneous_trace {E : Set ℝ}
    (hE : IsClosed E) (h0 : (0:ℝ)∈E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1))
    {u v : ℂ→ℝ} (huc : Continuous u) (hvc : Continuous v)
    (hu : HarmonicOnNhd u (realCarrier E)ᶜ) (hv : HarmonicOnNhd v (realCarrier E)ᶜ)
    (hub : ∀z,u z∈Icc (0:ℝ) 1) (hvb : ∀z,v z∈Icc (0:ℝ) 1)
    (htrace : ∀ξ∈realCarrier E,u ξ=v ξ) : u=v := by
  let A : Set ℝ := E∩Icc (-1) 1
  have hA : MeasurableSet A := hE.measurableSet.inter measurableSet_Icc
  have hb : Bornology.IsBounded A :=
    (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).isBounded.subset inter_subset_right
  have hm : 0<volume.real A := by
    have hmass := homogeneous_interval_mass hE (c:=0) (r:=1) (by norm_num) hk
      (by simpa only [mul_one,zero_sub,zero_add] using hden)
    exact hk.trans_le (by simpa only [A,mul_one,zero_sub,zero_add] using hmass)
  let w : ℂ→ℝ := fun z=>u z-v z
  have hw : HarmonicOnNhd w (realCarrier E)ᶜ := by convert! hu.sub hv using 1
  have hwc : Continuous w := by convert! huc.sub hvc using 1
  have hwb : ∀z∈(realCarrier E)ᶜ,|w z|≤1 := by
    intro z _
    dsimp only [w]
    apply abs_le.mpr
    constructor <;> linarith [(hub z).1,(hub z).2,(hvb z).1,(hvb z).2]
  have hwzero : ∀ξ∈realCarrier E,Tendsto w (𝓝[(realCarrier E)ᶜ] ξ) (𝓝 0) := by
    intro ξ hξ
    have hval : w ξ=0 := sub_eq_zero.mpr (htrace ξ hξ)
    simpa only [hval] using hwc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[(realCarrier E)ᶜ] ξ≤𝓝 ξ)
  have hzero := bounded_harmonic_zero_of_zero_denjoy_trace hE hA hb hm inter_subset_left
    hw zero_le_one hwb hwzero
  funext z
  by_cases hz : z∈realCarrier E
  · exact htrace z hz
  · exact sub_eq_zero.mp (hzero z hz)

theorem existsUnique_infiniteHarmonicCoordinate {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀c∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r))) (j : ℕ) :
    ∃!omega : ℂ→ℝ,Continuous omega ∧ HarmonicOnNhd omega (realCarrier E)ᶜ ∧
      (∀z,omega z∈Icc (0:ℝ) 1) ∧
      (∀ξ∈realCarrier E,omega ξ=harmonicCoordinateBoundary enum j ξ) := by
  obtain ⟨phi,hphi,omega,hoc,hoh,hob,hot,_,_⟩ :=
    exists_infiniteHarmonicCoordinate_subseq hE hmin hU enum D labels ha hb hk hk1 hden j
  refine ⟨omega,⟨hoc,hoh,hob,hot⟩,?_⟩
  intro v hv
  apply bounded_harmonic_eq_of_same_homogeneous_trace hE hmin.1 hk
    (by simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num))
    hv.1 hoc hv.2.1 hoh hv.2.2.1 hob
  intro ξ hξ
  exact (hv.2.2.2 ξ hξ).trans (hot ξ hξ).symm

#print axioms bounded_harmonic_eq_of_same_homogeneous_trace
#print axioms existsUnique_infiniteHarmonicCoordinate

end Cantor.InverseSpectral.InfiniteAbel
