module

public import Cantor.InverseSpectral.Realization.FiniteSlitImages
import all Mathlib.Basic.Complex.Basic

/-! # Actual finite boundary values on the two spectral axes -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set TauCeti
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteBoundary_negative_value {x : ℝ} (hx : x≤0) :
    ∃r : ℝ, 0≤r ∧ D.finiteQuasimomentumBoundary x=(r : ℂ)*I := by
  by_cases hx0 : x=0
  · exact ⟨0,le_rfl,by simp [hx0]⟩
  have hxlt : x<0 := lt_of_le_of_ne hx hx0
  have hfree : ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo x 0 := by
    intro u hu
    cases u with
    | none => simp only [criticalPrevertex] at hu; linarith [hu.2]
    | some u =>
      have h := (D.left_pos u.1).trans_le (D.criticalPrevertex_some_mem u.1 u.2).1
      linarith [hu.2]
  obtain ⟨r,hr,heq⟩ := D.finiteBoundary_edge_increment hfree ⟨hx,le_rfl⟩ ⟨le_rfl,hx⟩ hx
  rw [D.criticalEdgeAngle_negative hxlt,D.finiteQuasimomentumBoundary_zero] at heq
  have he : Complex.exp ((-Real.pi/2 : ℝ)*I)= -I := by rw [Complex.exp_mul_I];simp [neg_div]
  rw [he] at heq
  refine ⟨r,hr,?_⟩
  linear_combination -heq

theorem finiteBoundary_band_value {x : ℝ} (hx : 0≤x)
    (hband : ∀j : Fin N, x∉Ioo (D.left j) (D.right j)) :
    ∃r : ℝ, 0≤r ∧ D.finiteQuasimomentumBoundary x=(r : ℂ) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun j => D.left j≤x)
  by_cases hS : S.Nonempty
  · let j : Fin N := S.max' hS
    have hj : D.left j≤x := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    by_cases hxa : x=D.left j
    · refine ⟨D.finiteSlitBase j,(D.finiteSlitBase_pos j).le,?_⟩
      simpa only [hxa] using D.finiteBoundary_left j
    have hbx : D.right j≤x := by
      by_contra hb
      exact hband j ⟨lt_of_le_of_ne hj (Ne.symm hxa),lt_of_not_ge hb⟩
    have hbefore (k : Fin N) (hjk : j<k) : x<D.left k := by
      by_contra hk
      have hkS : k∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hk⟩
      have hkj : k≤j := Finset.le_max' S k hkS
      exact hjk.not_ge hkj
    have hright (k : Fin N) (hkj : k≤j) : D.right k≤D.right j := by
      rcases lt_or_eq_of_le hkj with hlt|heq
      · exact ((D.separated k j hlt).trans (D.width_pos j)).le
      · simp [heq]
    have hfree : ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo (D.right j) x := by
      intro u hu
      cases u with
      | none =>
        have h := (D.left_pos j).trans (D.width_pos j)
        simp only [criticalPrevertex] at hu
        linarith [hu.1]
      | some u =>
        by_cases hkj : u.1≤j
        · have h := (D.criticalPrevertex_some_mem u.1 u.2).2.trans (hright u.1 hkj)
          linarith [hu.1]
        · have h := (hbefore u.1 (lt_of_not_ge hkj)).trans_le
            (D.criticalPrevertex_some_mem u.1 u.2).1
          linarith [hu.2]
    have hangle : schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent (D.right j)=0 := by
      apply D.criticalEdgeAngle_band ((D.left_pos j).trans (D.width_pos j)).le
      intro k
      by_cases hkj : k≤j
      · exact Or.inr (hright k hkj)
      · exact Or.inl (D.separated j k (lt_of_not_ge hkj))
    obtain ⟨r,hr,heq⟩ := D.finiteBoundary_edge_increment hfree ⟨hbx,le_rfl⟩ ⟨le_rfl,hbx⟩ hbx
    rw [hangle,D.finiteBoundary_right] at heq
    simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at heq
    refine ⟨D.finiteSlitBase j+r,add_nonneg (D.finiteSlitBase_pos j).le hr,?_⟩
    push_cast
    linear_combination heq
  · have hleft (j : Fin N) : x<D.left j := by
      by_contra hj
      exact hS ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hj⟩⟩
    have hfree : ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo 0 x := by
      intro u hu
      cases u with
      | none => simp only [criticalPrevertex] at hu; linarith [hu.1]
      | some u =>
        have h := (hleft u.1).trans_le (D.criticalPrevertex_some_mem u.1 u.2).1
        linarith [hu.2]
    obtain ⟨r,hr,heq⟩ := D.finiteBoundary_edge_increment hfree ⟨hx,le_rfl⟩ ⟨le_rfl,hx⟩ hx
    rw [D.criticalEdgeAngle_band le_rfl (fun j => Or.inl (D.left_pos j)),
      D.finiteQuasimomentumBoundary_zero] at heq
    refine ⟨r,hr,?_⟩
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,sub_zero] using heq

#print axioms finiteBoundary_negative_value
#print axioms finiteBoundary_band_value

end Cantor.InverseSpectral.Realization.FiniteGapData
