module

public import Cantor.MainAssembly.ComplementaryGaps

/-! # Uniform homogeneity after filling arbitrary original gaps

The selected gaps remain removed and every other gap is filled. A point of
the original set keeps its original density. A new point either has a full
inner interval of radius r/2 in its filled gap or is within r/2 of an
original endpoint. The original density at that endpoint gives a constant
independent of the selected family. No separation or finiteness hypothesis
on the selected gaps is needed.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory

def filledGapSet (E : Set ℝ) (S : Set (ComplementaryGap E)) : Set ℝ :=
  Ici 0 \ ⋃ g∈S, g.carrier

theorem subset_filledGapSet {E : Set ℝ} (hmin : IsLeast E 0)
    (S : Set (ComplementaryGap E)) : E⊆filledGapSet E S := by
  intro x hx
  refine ⟨hmin.2 hx,?_⟩
  intro hg
  obtain ⟨g,hg⟩ := mem_iUnion.mp hg
  obtain ⟨hgs,hgx⟩ := mem_iUnion.mp hg
  exact g.not_mem hgx hx

theorem carrier_subset_filledGapSet {E : Set ℝ} (hmin : IsLeast E 0)
    {S : Set (ComplementaryGap E)} {g : ComplementaryGap E} (hg : g∉S) :
    g.carrier⊆filledGapSet E S := by
  intro x hx
  refine ⟨(hmin.2 g.left_mem).trans hx.1.le,?_⟩
  intro hs
  obtain ⟨h,hh⟩ := mem_iUnion.mp hs
  obtain ⟨hhS,hhx⟩ := mem_iUnion.mp hh
  have heq : g=h := ComplementaryGap.eq_of_mem_inter hx hhx
  apply hg
  simpa only [heq] using hhS

theorem filledGapSet_density {E : Set ℝ} (hclosed : IsClosed E) (hmin : IsLeast E 0)
    (hunbounded : ¬BddAbove E) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (S : Set (ComplementaryGap E)) :
    ∀ x∈filledGapSet E S, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (((min kappa 1)/2)*r)≤
        volume (filledGapSet E S∩Ioo (x-r) (x+r)) := by
  intro x hx r hr
  have hsub := subset_filledGapSet hmin S
  have hminpos : 0<min kappa 1 := lt_min hkappa (by norm_num)
  have hhalf : 0<r/2 := half_pos hr
  have htarget : ENNReal.ofReal (((min kappa 1)/2)*r)≤ENNReal.ofReal (kappa*(r/2)) := by
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left kappa 1) hr.le]
  have hendpoint (y : ℝ) (hy : y∈E) (hnear : |y-x|≤r/2) :
      ENNReal.ofReal (((min kappa 1)/2)*r)≤
        volume (filledGapSet E S∩Ioo (x-r) (x+r)) := by
    apply htarget.trans ((hden y hy (r/2) hhalf).trans (measure_mono ?_))
    intro z hz
    refine ⟨hsub hz.1,?_,?_⟩ <;>
      linarith [(abs_le.mp hnear).1,(abs_le.mp hnear).2,hz.2.1,hz.2.2]
  by_cases hxE : x∈E
  · exact hendpoint x hxE (by simpa only [sub_self,abs_zero] using hhalf.le)
  · obtain ⟨g,hgx⟩ := ComplementaryGap.exists_gap_of_not_mem hclosed hmin.1 hunbounded hx.1 hxE
    have hg : g∉S := fun hgS => hx.2 (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hgS,hgx⟩⟩)
    have hgap := carrier_subset_filledGapSet hmin hg
    by_cases hleft : r/2≤x-g.left
    · by_cases hright : r/2≤g.right-x
      · have hinner : Ioo (x-r/2) (x+r/2)⊆filledGapSet E S∩Ioo (x-r) (x+r) := by
          intro z hz
          refine ⟨hgap ⟨?_,?_⟩,?_,?_⟩ <;> linarith [hz.1,hz.2]
        have hlength : volume (Ioo (x-r/2) (x+r/2))=ENNReal.ofReal r := by
          rw [Real.volume_Ioo]
          congr 1
          ring
        apply (show ENNReal.ofReal (((min kappa 1)/2)*r)≤ENNReal.ofReal r from
          ENNReal.ofReal_le_ofReal (by
            nlinarith [mul_le_mul_of_nonneg_right (min_le_right kappa 1) hr.le])).trans
          (by rw [←hlength];exact measure_mono hinner)
      · apply hendpoint g.right g.right_mem
        rw [abs_of_pos (sub_pos.mpr hgx.2)]
        exact (lt_of_not_ge hright).le
    · apply hendpoint g.left g.left_mem
      rw [abs_of_neg (sub_neg.mpr hgx.1)]
      linarith [lt_of_not_ge hleft]

#print axioms subset_filledGapSet
#print axioms carrier_subset_filledGapSet
#print axioms filledGapSet_density

end Cantor.MainAssembly
