module

public import Cantor.InverseSpectral.Realization.FiniteAxisImages
public import Cantor.InverseSpectral.Comb.Boundary

/-! # Exact actual boundary image of the constructed finite spectral map -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set UpperHalfPlane

variable {N : ℕ} (D : FiniteGapData N)

theorem range_finiteBoundary_eq_comb :
    Set.range D.finiteQuasimomentumBoundary=D.finiteCombData.boundary := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hx : 0≤x
    · by_cases hg : ∃j : Fin N, x∈Ioo (D.left j) (D.right j)
      · obtain ⟨j,hj⟩ := hg
        obtain ⟨hre,hlo,hhi⟩ := D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hj)
        by_cases him : (D.finiteQuasimomentumBoundary x).im=0
        · exact Or.inl (Or.inl ⟨by rw [hre];exact (D.finiteSlitBase_pos j).le,him⟩)
        · exact Or.inr ⟨lt_of_le_of_ne hlo (Ne.symm him),j,hre,hhi⟩
      · obtain ⟨r,hr,heq⟩ := D.finiteBoundary_band_value hx (fun j hj => hg ⟨j,hj⟩)
        exact Or.inl (Or.inl (by simpa only [heq,Complex.ofReal_re,Complex.ofReal_im] using ⟨hr,rfl⟩))
    · obtain ⟨r,hr,heq⟩ := D.finiteBoundary_negative_value (le_of_not_ge hx)
      refine Or.inl (Or.inr ?_)
      rw [heq]
      constructor
      · simp [Complex.mul_re]
      · simpa [Complex.mul_im] using hr
  · intro hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨x,_,hx⟩ := D.exists_positive_boundary_value hz.1
      refine ⟨x,hx.trans ?_⟩
      exact Complex.ext (by simp) (by simpa using hz.2.symm)
    · obtain ⟨x,_,hx⟩ := D.exists_negative_boundary_value hz.2
      refine ⟨x,hx.trans ?_⟩
      apply Complex.ext
      · simpa [Complex.mul_re] using hz.1.symm
      · simp [Complex.mul_im]
    · obtain ⟨hzi,j,hre,hhi⟩ := hz
      have hmem : z∈D.finiteQuasimomentumBoundary '' Icc (D.left j) (D.right j) := by
        rw [D.finiteBoundary_gap_image]
        exact ⟨hre,hzi.le,hhi⟩
      obtain ⟨x,_,hx⟩ := hmem
      exact ⟨x,hx⟩

theorem finiteExtension_frontier_image :
    D.finiteQuasimomentumExtension '' frontier upperHalfPlaneSet=
      frontier D.finiteCombData.domain := by
  have hfront : frontier upperHalfPlaneSet={z : ℂ | z.im=0} := by
    rw [isOpen_upperHalfPlaneSet.frontier_eq,Complex.closure_setOfPred_lt_im]
    ext z
    change (0≤z.im ∧ ¬0<z.im)↔z.im=0
    constructor
    · intro h; linarith
    · intro h; simp [h]
  rw [hfront,D.finiteCombData.frontier_domain]
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    have heq : z=(z.re : ℂ) := Complex.ext (by simp) (by simpa using hz)
    rw [heq,D.finiteQuasimomentumExtension_ofReal]
    rw [← D.range_finiteBoundary_eq_comb]
    exact mem_range_self z.re
  · intro hw
    rw [← D.range_finiteBoundary_eq_comb] at hw
    obtain ⟨x,rfl⟩ := hw
    exact ⟨(x : ℂ),by simp,D.finiteQuasimomentumExtension_ofReal x⟩

#print axioms range_finiteBoundary_eq_comb
#print axioms finiteExtension_frontier_image

end Cantor.InverseSpectral.Realization.FiniteGapData
