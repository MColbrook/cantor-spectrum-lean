module

public import Cantor.MainAssembly.ComplementaryGaps
public import Cantor.InverseSpectral.DirectCauchy.Compactification

/-! # Exact complementary-gap geometry under reciprocal compactification -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open Cantor.MainAssembly Cantor.InverseSpectral.DirectCauchy

theorem compactified_gap_disjoint {E : Set ℝ} (hmin : IsLeast E 0) (g : ComplementaryGap E) :
    Disjoint (compactSpectrum E) (Ioo (spectralCompactification g.right) (spectralCompactification g.left)) := by
  have ha0 : 0≤g.left := hmin.2 g.left_mem
  have hb0 : 0≤g.right := hmin.2 g.right_mem
  apply Set.disjoint_left.mpr
  intro t htK ht
  rcases htK with rfl | ⟨s,hs,rfl⟩
  · have hbpos : 0<spectralCompactification g.right := spectralCompactification_pos hb0
    exact not_lt_of_ge hbpos.le ht.1
  · have hs0 : 0≤s := hmin.2 hs
    simp only [spectralCompactification,inv_eq_one_div] at ht
    have hsb := (div_lt_div_iff₀ (by linarith : 0<g.right+1) (by linarith : 0<s+1)).mp ht.1
    have has := (div_lt_div_iff₀ (by linarith : 0<s+1) (by linarith : 0<g.left+1)).mp ht.2
    exact g.not_mem ⟨by linarith,by linarith⟩ hs

theorem mem_compactified_gap {E : Set ℝ} (hmin : IsLeast E 0) (g : ComplementaryGap E)
    {x : ℝ} (hx : x∈g.carrier) :
    spectralCompactification x∈Ioo (spectralCompactification g.right) (spectralCompactification g.left) := by
  have ha0 : 0≤g.left := hmin.2 g.left_mem
  have hb0 : 0≤g.right := hmin.2 g.right_mem
  have hx0 : 0≤x := ha0.trans hx.1.le
  simp only [spectralCompactification,inv_eq_one_div]
  constructor
  · apply (div_lt_div_iff₀ (by linarith : 0<g.right+1) (by linarith : 0<x+1)).mpr
    linarith [hx.2]
  · apply (div_lt_div_iff₀ (by linarith : 0<x+1) (by linarith : 0<g.left+1)).mpr
    linarith [hx.1]

theorem spectralCompactification_injective (x y : ℝ)
    (h : spectralCompactification x=spectralCompactification y) : x=y := by
  have hinv : x+1=y+1 := inv_injective h
  linarith

#print axioms compactified_gap_disjoint
#print axioms mem_compactified_gap
#print axioms spectralCompactification_injective

end Cantor.InverseSpectral.InfiniteAbel
