module

public import Cantor.InverseSpectral.Realization.FiniteProperness
import all Mathlib.Basic.Complex.Basic

/-! # Both complete positive axes occur as actual finite boundary values -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_negative_boundary_value {t : ℝ} (ht : 0≤t) :
    ∃x : ℝ, x≤0 ∧ D.finiteQuasimomentumBoundary x=(t : ℂ)*I := by
  obtain ⟨S,hS⟩ := D.finiteExtension_norm_proper (t+1)
  let x : ℝ := -(max S 0+1)
  have hx : x≤0 := by dsimp only [x];linarith [le_max_right S 0]
  have hnorm : S≤‖(x : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hx]
    dsimp only [x]
    linarith [le_max_left S 0]
  have hb := hS (x : ℂ) (by simp) hnorm
  obtain ⟨r,hr,hval⟩ := D.finiteBoundary_negative_value hx
  rw [D.finiteQuasimomentumExtension_ofReal,hval,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hr,Complex.norm_I,mul_one] at hb
  have hc : ContinuousOn (fun y => (D.finiteQuasimomentumBoundary y).im) (Icc x 0) :=
    (Complex.continuous_im.comp D.continuous_finiteQuasimomentumBoundary).continuousOn
  have hmem : t∈Icc (D.finiteQuasimomentumBoundary 0).im (D.finiteQuasimomentumBoundary x).im := by
    simp only [D.finiteQuasimomentumBoundary_zero,Complex.zero_im,hval,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero,mem_Icc]
    exact ⟨ht,by linarith⟩
  obtain ⟨y,hy,hyev⟩ := intermediate_value_Icc' hx hc hmem
  obtain ⟨s,hs,hsy⟩ := D.finiteBoundary_negative_value hy.2
  have hst : s=t := by simpa [hsy,Complex.mul_im] using hyev
  refine ⟨y,hy.2,?_⟩
  simpa only [hst] using hsy

theorem exists_positive_boundary_value {t : ℝ} (ht : 0≤t) :
    ∃x : ℝ, 0≤x ∧ D.finiteQuasimomentumBoundary x=(t : ℂ) := by
  obtain ⟨S,hS⟩ := D.finiteExtension_norm_proper (t+1)
  let total : ℝ := ∑j : Fin N, D.right j
  let x : ℝ := max (max S 0) total+1
  have hx : 0≤x := by dsimp only [x];linarith [le_max_right S 0,le_max_left (max S 0) total]
  have hnorm : S≤‖(x : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg hx]
    dsimp only [x]
    linarith [le_max_left S 0,le_max_left (max S 0) total]
  have hb := hS (x : ℂ) (by simp) hnorm
  have hright (j : Fin N) : D.right j≤x := by
    have hsum : D.right j≤total := Finset.single_le_sum
      (fun k _ => ((D.left_pos k).trans (D.width_pos k)).le) (Finset.mem_univ j)
    dsimp only [x]
    linarith [le_max_right (max S 0) total]
  obtain ⟨r,hr,hval⟩ := D.finiteBoundary_band_value hx
    (fun j hj => hj.2.not_ge (hright j))
  rw [D.finiteQuasimomentumExtension_ofReal,hval,Complex.norm_real,Real.norm_of_nonneg hr] at hb
  have hc : ContinuousOn (fun y => (D.finiteQuasimomentumBoundary y).re) (Icc 0 x) :=
    (Complex.continuous_re.comp D.continuous_finiteQuasimomentumBoundary).continuousOn
  have hmem : t∈Icc (D.finiteQuasimomentumBoundary 0).re (D.finiteQuasimomentumBoundary x).re := by
    simp only [D.finiteQuasimomentumBoundary_zero,Complex.zero_re,hval,Complex.ofReal_re,mem_Icc]
    exact ⟨ht,by linarith⟩
  obtain ⟨y,hy,hyev⟩ := intermediate_value_Icc hx hc hmem
  by_cases hgap : ∃j : Fin N, y∈Ioo (D.left j) (D.right j)
  · obtain ⟨j,hj⟩ := hgap
    have hbase : D.finiteSlitBase j=t :=
      (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hj)).1.symm.trans hyev
    exact ⟨D.left j,(D.left_pos j).le,by rw [D.finiteBoundary_left,hbase]⟩
  · obtain ⟨s,hs,hsy⟩ := D.finiteBoundary_band_value hy.1
      (fun j hj => hgap ⟨j,hj⟩)
    have hst : s=t := by simpa only [hsy,Complex.ofReal_re] using hyev
    exact ⟨y,hy.1,by simpa only [hst] using hsy⟩

#print axioms exists_negative_boundary_value
#print axioms exists_positive_boundary_value

end Cantor.InverseSpectral.Realization.FiniteGapData
