module

public import Cantor.InverseSpectral.InfiniteAbel.GapDiscGeometry
public import Cantor.InverseSpectral.InfiniteAbel.CompactDivisorGeometry
public import Cantor.InverseSpectral.InfiniteAbel.CompactBoundaryWeights
public import Cantor.InverseSpectral.InfiniteAbel.KelvinCoordinates
public import Mathlib.Topology.DiscreteSubset

/-! # Actual divisor nodes have no accumulation point in the Denjoy domain

A genuine complementary-gap neighbourhood avoids every other closed
gap, while its own divisor contributes a single point. Nonreal and
negative real neighbourhoods contain no nodes. Reciprocal coordinates
transport this local discreteness to the actual compact spectral domain.
No separation or discreteness hypothesis is imposed on the divisor.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

theorem gap_nodes_compl_mem_codiscreteWithin {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ≃ComplementaryGap E) (p : ℕ→ℝ)
    (hp : ∀j,p j∈Icc (enum j).left (enum j).right) :
    (Set.range (fun j=>(p j : ℂ)))ᶜ∈codiscreteWithin (realCarrier E)ᶜ := by
  classical
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsWithin]
  intro z hz
  have hp0 (j : ℕ) : 0≤p j := (hmin.2 (enum j).left_mem).trans (hp j).1
  by_cases him : z.im=0
  · have hzreal : z=(z.re : ℂ) := by apply Complex.ext <;> simp only [ofReal_re,ofReal_im,him]
    have hnot : z.re∉E := fun h=>hz ⟨him,h⟩
    by_cases hnegative : z.re<0
    · have hnear : {w : ℂ|w.re<0}∈𝓝 z :=
        (isOpen_lt continuous_re continuous_const).mem_nhds hnegative
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnear] with w hw
      rintro ⟨j,rfl⟩
      exact (not_lt_of_ge (hp0 j)) (by simpa only [ofReal_re] using hw)
    · obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU (le_of_not_gt hnegative) hnot
      let k : ℕ := enum.symm g
      have hk : enum k=g := enum.apply_symm_apply g
      obtain ⟨R,hR,hdisc,havoid⟩ := exists_gap_disc_avoiding_other_nodes g hg
      have hnear : ball (z.re : ℂ) R∈𝓝 z := by rw [←hzreal];exact ball_mem_nhds _ hR
      have hown : ∀ᶠw in 𝓝[(realCarrier E)ᶜ\{z}] z,w≠(p k : ℂ) := by
        by_cases heq : (p k : ℂ)=z
        · filter_upwards [self_mem_nhdsWithin] with w hw
          simpa only [heq,mem_singleton_iff] using hw.2
        · exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm heq))
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,hown] with w hw hown
      rintro ⟨j,rfl⟩
      by_cases hj : j=k
      · exact hown (by rw [hj])
      · exact havoid (enum j) (by intro h;apply hj;apply enum.injective;rw [hk];exact h)
          (p j) (hp j) hw
  · have hnear : {w : ℂ|w.im≠0}∈𝓝 z :=
      (isClosed_eq continuous_im continuous_const).isOpen_compl.mem_nhds him
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear] with w hw
    rintro ⟨j,rfl⟩
    exact hw (ofReal_im (p j))

theorem compact_gap_nodes_compl_mem_codiscreteWithin {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ≃ComplementaryGap E) (p : ℕ→ℝ)
    (hp : ∀j,p j∈Icc (enum j).left (enum j).right) :
    (Set.range (fun j=>(spectralCompactification (p j) : ℂ)))ᶜ∈
      codiscreteWithin (realCarrier (compactSpectrum E))ᶜ := by
  classical
  have hphysical := gap_nodes_compl_mem_codiscreteWithin hE hmin hU enum p hp
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsWithin] at hphysical ⊢
  intro w hw
  have hw0 : w≠0 := by intro h;apply hw;rw [h];exact ⟨by simp,Or.inl rfl⟩
  have hT : ContinuousAt kelvinCoordinate w := ((continuousAt_id.inv₀ hw0).sub continuousAt_const)
  have hwP : kelvinCoordinate w∈(realCarrier E)ᶜ := fun h=>hw ((mem_compactCarrier_iff_kelvinCoordinate hw0).mpr h)
  have hmap : Tendsto kelvinCoordinate (𝓝[(realCarrier (compactSpectrum E))ᶜ\{w}] w)
      (𝓝[(realCarrier E)ᶜ\{kelvinCoordinate w}] (kelvinCoordinate w)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hT.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_compl_singleton.mem_nhds hw0)] with z hz hz0
    refine ⟨?_,?_⟩
    · exact fun h=>hz.1 ((mem_compactCarrier_iff_kelvinCoordinate hz0).mpr h)
    · intro heq
      apply hz.2
      apply inv_injective
      exact sub_left_injective heq
  filter_upwards [hmap (hphysical (kelvinCoordinate w) hwP)] with z hz
  rintro ⟨j,rfl⟩
  apply hz
  refine ⟨j,?_⟩
  exact (kelvinCoordinate_compactification (p j)).symm

#print axioms gap_nodes_compl_mem_codiscreteWithin
#print axioms compact_gap_nodes_compl_mem_codiscreteWithin

end Cantor.InverseSpectral.InfiniteAbel
