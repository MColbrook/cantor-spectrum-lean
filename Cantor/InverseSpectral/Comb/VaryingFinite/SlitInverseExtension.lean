module

public import Cantor.InverseSpectral.Comb.VaryingFinite.SlitCornerAxisLimits
public import Cantor.InverseSpectral.Comb.VaryingFinite.UniformInverseBound

/-! # Constructed bounded inverse extensions on actual finite slit quarters

Actual oriented side limits and ordinary real limits construct the
punctured-axis extension. The genuine compact Pick measure bounds it
uniformly. No value at the slit base is an input.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N) (j : Fin N) {G S R : ℝ}

theorem exists_actual_inverse_quarter_extension {T : ℂ → ℂ}
    (hG : (∑ k : Fin N, (D.right k-D.left k)) ≤ G)
    (hS : D.pickSupportRadius ≤ S) (hR : 0 < R)
    (hTd : DifferentiableOn ℂ T (openQuarterDisk R))
    (hmap : MapsTo T (openQuarterDisk R) D.finiteCombData.domain)
    (haxis : ∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 →
      ∃ v : ℝ, Tendsto (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet ∘ T)
        (𝓝[openQuarterDisk R] z) (𝓝 (v:ℂ)))
    (hnorm : ∀ z ∈ openQuarterDisk R, ‖T z‖ ≤ D.finiteSlitBase j+R) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedQuarterPunctured R) ∧
      DifferentiableOn ℂ F (openQuarterDisk R) ∧
      EqOn F (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet ∘ T) (openQuarterDisk R) ∧
      (∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 → (F z).im = 0) ∧
      (∀ z ∈ closedQuarterPunctured R, ‖F z‖ ≤ (S+1+D.finiteSlitBase j+R+G/2)^2) := by
  have hInvd : DifferentiableOn ℂ
      (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet) D.finiteCombData.domain :=
    (DifferentiableOn.invFunOn
      (fun z hz => (D.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
      isOpen_upperHalfPlaneSet D.finiteQuasimomentumExtension_bijOn.injOn).mono
        D.finiteQuasimomentumExtension_bijOn.surjOn
  apply exists_quarter_axis_extension (hInvd.comp hTd hmap) haxis
  intro z hz
  have hG0 : 0 ≤ G := (Finset.sum_nonneg
    (fun k _ => (sub_pos.mpr (D.width_pos k)).le)).trans hG
  have hS0 : 0 < S := D.pickSupportRadius_pos.trans_le hS
  have hbound := D.norm_actual_inverse_le_of_support_budget hG hS (hmap hz)
  have hlo : 0 ≤ S+1+‖T z‖+G/2 := by positivity
  have hhi : S+1+‖T z‖+G/2 ≤ S+1+D.finiteSlitBase j+R+G/2 := by linarith [hnorm z hz]
  exact hbound.trans (by nlinarith)

theorem exists_actual_left_corner_inverse_extension
    (hG : (∑ k : Fin N, (D.right k-D.left k)) ≤ G)
    (hS : D.pickSupportRadius ≤ S) (hR : 0 < R)
    (hbase : R < D.finiteSlitBase j) (hheight : R < D.finiteSlitHeight j)
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedQuarterPunctured R) ∧
      DifferentiableOn ℂ F (openQuarterDisk R) ∧
      EqOn F (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet ∘ D.slitLeftCornerTarget j) (openQuarterDisk R) ∧
      (∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 → (F z).im = 0) ∧
      (∀ z ∈ closedQuarterPunctured R, ‖F z‖ ≤ (S+1+D.finiteSlitBase j+R+G/2)^2) := by
  apply D.exists_actual_inverse_quarter_extension j hG hS hR
    (show DifferentiableOn ℂ (D.slitLeftCornerTarget j) (openQuarterDisk R) from
      (differentiableOn_id.const_mul I).const_add (D.finiteSlitBase j:ℂ))
    (D.slitLeftCornerTarget_mapsTo j hbase hsep)
    (D.slitLeftCorner_inverse_axis_limits j hbase hheight hsep)
  intro z hz
  have h := norm_add_le (D.finiteSlitBase j:ℂ) (I*z)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (D.finiteSlitBase_pos j),norm_I,one_mul] at h
  exact h.trans (by linarith [hz.1])

theorem exists_actual_right_corner_inverse_extension
    (hG : (∑ k : Fin N, (D.right k-D.left k)) ≤ G)
    (hS : D.pickSupportRadius ≤ S) (hR : 0 < R)
    (hheight : R < D.finiteSlitHeight j)
    (hsep : ∀ k, k ≠ j → R < |D.finiteSlitBase k-D.finiteSlitBase j|) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedQuarterPunctured R) ∧
      DifferentiableOn ℂ F (openQuarterDisk R) ∧
      EqOn F (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet ∘ D.slitRightCornerTarget j) (openQuarterDisk R) ∧
      (∀ z ∈ closedQuarterPunctured R, z.im = 0 ∨ z.re = 0 → (F z).im = 0) ∧
      (∀ z ∈ closedQuarterPunctured R, ‖F z‖ ≤ (S+1+D.finiteSlitBase j+R+G/2)^2) := by
  apply D.exists_actual_inverse_quarter_extension j hG hS hR
    (show DifferentiableOn ℂ (D.slitRightCornerTarget j) (openQuarterDisk R) from
      differentiableOn_id.const_add (D.finiteSlitBase j:ℂ))
    (D.slitRightCornerTarget_mapsTo j hsep)
    (D.slitRightCorner_inverse_axis_limits j hheight hsep)
  intro z hz
  have h := norm_add_le (D.finiteSlitBase j:ℂ) z
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (D.finiteSlitBase_pos j)] at h
  exact h.trans (by linarith [hz.1])

#print axioms exists_actual_inverse_quarter_extension
#print axioms exists_actual_left_corner_inverse_extension
#print axioms exists_actual_right_corner_inverse_extension

end Cantor.InverseSpectral.Realization.FiniteGapData
