module

public import Cantor.InverseSpectral.Comb.VaryingFinite.PhysicalSideLimits

/-! # Constructed physical preimages on both sides of every open slit

The actual continuous spectral boundary values run from zero height to
the actual positive critical height on each half-gap. The real
intermediate-value theorem constructs an interior preimage on each
side for every strictly intermediate slit height.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_left_half_gap_slit_preimage (j : Fin N) {t : ℝ}
    (ht : 0 < t) (hth : t < D.finiteSlitHeight j) :
    ∃ x ∈ Ioo (D.left j) (D.criticalRoot j),
      D.finiteQuasimomentumExtension (x:ℂ) = (D.finiteSlitBase j:ℂ)+(t:ℂ)*I := by
  have hc : ContinuousOn (fun x => (D.finiteQuasimomentumBoundary x).im)
      (Icc (D.left j) (D.criticalRoot j)) :=
    (Complex.continuous_im.comp D.continuous_finiteQuasimomentumBoundary).continuousOn
  have hval : t ∈ Icc (D.finiteQuasimomentumBoundary (D.left j)).im
      (D.finiteQuasimomentumBoundary (D.criticalRoot j)).im := by
    simpa only [D.finiteBoundary_left,D.finiteBoundary_critical,Complex.ofReal_im,
      Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using ⟨ht.le,hth.le⟩
  obtain ⟨x,hx,hxt⟩ := intermediate_value_Icc (D.criticalRoot_mem j).1.le hc hval
  change (D.finiteQuasimomentumBoundary x).im = t at hxt
  have hxa : D.left j < x := by
    apply lt_of_le_of_ne hx.1
    intro heq
    rw [← heq,D.finiteBoundary_left,Complex.ofReal_im] at hxt
    exact ht.ne' hxt.symm
  have hxc : x < D.criticalRoot j := by
    apply lt_of_le_of_ne hx.2
    intro heq
    rw [heq,D.finiteBoundary_critical] at hxt
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] at hxt
    exact hth.ne hxt.symm
  refine ⟨x,⟨hxa,hxc⟩,?_⟩
  rw [D.finiteQuasimomentumExtension_ofReal]
  apply Complex.ext
  · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using
      (D.finiteBoundary_mem_slit j ⟨hx.1,hx.2.trans (D.criticalRoot_mem j).2.le⟩).1
  · simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using hxt

theorem exists_right_half_gap_slit_preimage (j : Fin N) {t : ℝ}
    (ht : 0 < t) (hth : t < D.finiteSlitHeight j) :
    ∃ x ∈ Ioo (D.criticalRoot j) (D.right j),
      D.finiteQuasimomentumExtension (x:ℂ) = (D.finiteSlitBase j:ℂ)+(t:ℂ)*I := by
  have hc : ContinuousOn (fun x => -(D.finiteQuasimomentumBoundary x).im)
      (Icc (D.criticalRoot j) (D.right j)) :=
    (Complex.continuous_im.comp D.continuous_finiteQuasimomentumBoundary).neg.continuousOn
  have hval : -t ∈ Icc (-(D.finiteQuasimomentumBoundary (D.criticalRoot j)).im)
      (-(D.finiteQuasimomentumBoundary (D.right j)).im) := by
    simp only [D.finiteBoundary_right,D.finiteBoundary_critical,Complex.ofReal_im,
      Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,zero_add,neg_zero]
    exact ⟨neg_le_neg hth.le,neg_nonpos.mpr ht.le⟩
  obtain ⟨x,hx,hxt⟩ := intermediate_value_Icc (D.criticalRoot_mem j).2.le hc hval
  have hxt' : (D.finiteQuasimomentumBoundary x).im = t := neg_injective hxt
  have hxc : D.criticalRoot j < x := by
    apply lt_of_le_of_ne hx.1
    intro heq
    rw [← heq,D.finiteBoundary_critical] at hxt'
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] at hxt'
    exact hth.ne hxt'.symm
  have hxb : x < D.right j := by
    apply lt_of_le_of_ne hx.2
    intro heq
    rw [heq,D.finiteBoundary_right,Complex.ofReal_im] at hxt'
    exact ht.ne' hxt'.symm
  refine ⟨x,⟨hxc,hxb⟩,?_⟩
  rw [D.finiteQuasimomentumExtension_ofReal]
  apply Complex.ext
  · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using
      (D.finiteBoundary_mem_slit j ⟨(D.criticalRoot_mem j).1.le.trans hx.1,hx.2⟩).1
  · simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using hxt'

#print axioms exists_left_half_gap_slit_preimage
#print axioms exists_right_half_gap_slit_preimage

end Cantor.InverseSpectral.Realization.FiniteGapData
