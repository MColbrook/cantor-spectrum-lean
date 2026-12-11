module

public import Cantor.InverseSpectral.Realization.FiniteExtension
import all Mathlib.Basic.Complex.Basic

/-! # Actual horizontal edges between consecutive finite spectral gaps -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set TauCeti
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem criticalEdgeAngle_band {x : ℝ} (hx : 0≤x)
    (hside : ∀j : Fin N, x<D.left j ∨ D.right j≤x) :
    schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent x=0 := by
  rw [D.criticalEdgeAngle_eq,ite_eq_right (not_lt.mpr hx)]
  have hs : (∑j : Fin N, D.gapTurning j x)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rcases hside j with hbefore|hafter
    · exact D.gapTurning_eq_zero_of_before j hbefore
    · exact D.gapTurning_eq_zero_of_after j hafter
  rw [hs]
  ring

theorem exists_positive_horizontal_increment {p q : ℝ} (hpq : p<q)
    (hfree : ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo p q)
    (hangle : schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent p=0) :
    ∃r : ℝ, 0<r ∧ D.quasimomentumBoundary q=D.quasimomentumBoundary p+(r : ℂ) := by
  let B : ℝ → ℂ := schwarzChristoffelBoundary D.criticalPrevertex D.criticalExponent ⟨I,by simp⟩
  have hp : p∈Icc p q := ⟨le_rfl,hpq.le⟩
  have hq : q∈Icc p q := ⟨hpq.le,le_rfl⟩
  have hinj := schwarzChristoffelBoundary_injOn_Icc D.criticalPrevertex D.criticalExponent
    ⟨I,by simp⟩ (fun u _ => hfree u)
    (D.criticalExponent_sum_gt p) (D.criticalExponent_sum_gt q)
  have hne : B q-B p≠0 := by
    intro heq
    exact hpq.ne' (hinj hq hp (sub_eq_zero.mp heq))
  have hinc := schwarzChristoffelBoundary_sub_eq_norm_mul D.criticalPrevertex D.criticalExponent
    ⟨I,by simp⟩ (fun u _ => hfree u)
    (D.criticalExponent_sum_gt p) (D.criticalExponent_sum_gt q) hq hp hpq.le
  rw [hangle] at hinc
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at hinc
  refine ⟨‖B q-B p‖/2,half_pos (norm_pos_iff.mpr hne),?_⟩
  change B q/2=B p/2+((‖B q-B p‖/2 : ℝ) : ℂ)
  push_cast
  dsimp only [B] at hinc ⊢
  linear_combination hinc/2

theorem initial_band_free [NeZero N] :
    ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo 0 (D.left 0) := by
  intro u hu
  cases u with
  | none => simp only [criticalPrevertex] at hu; linarith [hu.1]
  | some u =>
    obtain ⟨k,i⟩ := u
    have hleft : D.left 0≤D.left k := by
      by_cases hk : k=0
      · simp [hk]
      · exact ((D.width_pos 0).trans (D.separated 0 k (Fin.pos_iff_ne_zero.mpr hk))).le
    have h := hleft.trans (D.criticalPrevertex_some_mem k i).1
    linarith [hu.2]

theorem initial_band_increment [NeZero N] :
    ∃r : ℝ, 0<r ∧ D.quasimomentumBoundary (D.left 0)=D.quasimomentumBoundary 0+(r : ℂ) :=
  D.exists_positive_horizontal_increment (D.left_pos 0) D.initial_band_free
    (D.criticalEdgeAngle_band le_rfl (fun j => Or.inl (D.left_pos j)))

theorem inter_band_free {i j : Fin N} (hij : i.val+1=j.val) :
    ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo (D.right i) (D.left j) := by
  intro u hu
  cases u with
  | none =>
    have hp : 0<D.right i := (D.left_pos i).trans (D.width_pos i)
    simp only [criticalPrevertex] at hu
    linarith [hu.1]
  | some u =>
    obtain ⟨k,l⟩ := u
    by_cases hki : k ≤ i
    · have hright : D.right k≤D.right i := by
        rcases lt_or_eq_of_le hki with hlt|heq
        · exact ((D.separated k i hlt).trans (D.width_pos i)).le
        · simp [heq]
      have h := (D.criticalPrevertex_some_mem k l).2.trans hright
      linarith [hu.1]
    · have hjk : j≤k := by omega
      have hleft : D.left j≤D.left k := by
        rcases lt_or_eq_of_le hjk with hlt|heq
        · exact ((D.width_pos j).trans (D.separated j k hlt)).le
        · simp [heq]
      have h := hleft.trans (D.criticalPrevertex_some_mem k l).1
      linarith [hu.2]

theorem inter_band_increment {i j : Fin N} (hij : i.val+1=j.val) :
    ∃r : ℝ, 0<r ∧ D.quasimomentumBoundary (D.left j)=D.quasimomentumBoundary (D.right i)+(r : ℂ) := by
  have hijlt : i<j := by omega
  apply D.exists_positive_horizontal_increment (D.separated i j hijlt) (D.inter_band_free hij)
  apply D.criticalEdgeAngle_band ((D.left_pos i).trans (D.width_pos i)).le
  intro k
  by_cases hki : k ≤ i
  · right
    rcases lt_or_eq_of_le hki with hlt|heq
    · exact ((D.separated k i hlt).trans (D.width_pos i)).le
    · simp [heq]
  · left
    exact D.separated i k (lt_of_not_ge hki)

#print axioms criticalEdgeAngle_band
#print axioms exists_positive_horizontal_increment
#print axioms initial_band_free
#print axioms initial_band_increment
#print axioms inter_band_free
#print axioms inter_band_increment

end Cantor.InverseSpectral.Realization.FiniteGapData
