module

public import Cantor.InverseSpectral.Realization.FiniteSpectralNormalization

/-! # Exact finite spectral boundary directions

The two sides of each gap have arguments +pi/2 and -pi/2.
Every other complete gap contributes zero turning. The negative spectral
axis has direction -pi/2. These statements concern the actual SC data.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set TauCeti
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def gapTurning (j : Fin N) (x : ℝ) : ℝ :=
  if x<D.left j then 0 else if x<D.criticalRoot j then 1/2 else if x<D.right j then -1/2 else 0

theorem gapTurning_eq_sum (j : Fin N) (x : ℝ) : D.gapTurning j x=
    ∑i : Fin 3, if x<D.criticalPrevertex (some (j,i)) then D.criticalExponent (some (j,i)) else 0 := by
  have hl := (D.criticalRoot_mem j).1
  have hr := (D.criticalRoot_mem j).2
  by_cases ha : x<D.left j
  · have hc : x<D.criticalRoot j := ha.trans hl
    have hb : x<D.right j := hc.trans hr
    norm_num [gapTurning,criticalPrevertex,criticalExponent,Fin.sum_univ_succ,ha,hc,hb]
  · by_cases hc : x<D.criticalRoot j
    · have hb : x<D.right j := hc.trans hr
      norm_num [gapTurning,criticalPrevertex,criticalExponent,Fin.sum_univ_succ,ha,hc,hb]
    · by_cases hb : x<D.right j <;>
        simp [gapTurning,criticalPrevertex,criticalExponent,Fin.sum_univ_succ,ha,hc,hb]

theorem criticalEdgeAngle_eq (x : ℝ) :
    schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent x=
      Real.pi*((if x<0 then -1/2 else 0)+∑j : Fin N, D.gapTurning j x) := by
  rw [schwarzChristoffelEdgeAngle_eq_sum_filter,Finset.sum_filter]
  congr 1
  simp only [Fintype.sum_option,Fintype.sum_prod_type]
  simp_rw [← D.gapTurning_eq_sum]
  rfl

theorem gapTurning_eq_zero_of_before (j : Fin N) {x : ℝ} (hx : x<D.left j) :
    D.gapTurning j x=0 := by simp [gapTurning,hx]

theorem gapTurning_eq_zero_of_after (j : Fin N) {x : ℝ} (hx : D.right j≤x) :
    D.gapTurning j x=0 := by
  have ha : ¬x<D.left j := by linarith [D.width_pos j]
  have hc : ¬x<D.criticalRoot j := by linarith [(D.criticalRoot_mem j).2]
  simp [gapTurning,ha,hc,not_lt.mpr hx]

theorem gapTurning_eq_zero_other {j k : Fin N} (hkj : k≠j) {x : ℝ}
    (hx : x∈Icc (D.left j) (D.right j)) : D.gapTurning k x=0 := by
  rcases lt_or_gt_of_ne hkj with hlo|hhi
  · exact D.gapTurning_eq_zero_of_after k ((D.separated k j hlo).le.trans hx.1)
  · exact D.gapTurning_eq_zero_of_before k (hx.2.trans_lt (D.separated j k hhi))

theorem criticalEdgeAngle_left (j : Fin N) {x : ℝ}
    (hx : x∈Ico (D.left j) (D.criticalRoot j)) :
    schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent x=Real.pi/2 := by
  have hx0 : ¬x<0 := by linarith [D.left_pos j,hx.1]
  have hown : D.gapTurning j x=1/2 := by
    simp [gapTurning,not_lt.mpr hx.1,hx.2]
  have hsum : (∑k : Fin N, D.gapTurning k x)=D.gapTurning j x := by
    apply Finset.sum_eq_single j
    · intro k _ hkj
      exact D.gapTurning_eq_zero_other hkj ⟨hx.1,hx.2.le.trans (D.criticalRoot_mem j).2.le⟩
    · simp
  rw [D.criticalEdgeAngle_eq,if_neg hx0,hsum,hown]
  ring

theorem criticalEdgeAngle_right (j : Fin N) {x : ℝ}
    (hx : x∈Ico (D.criticalRoot j) (D.right j)) :
    schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent x= -Real.pi/2 := by
  have hx0 : ¬x<0 := by linarith [D.left_pos j,(D.criticalRoot_mem j).1,hx.1]
  have ha : ¬x<D.left j := by linarith [(D.criticalRoot_mem j).1,hx.1]
  have hown : D.gapTurning j x= -1/2 := by
    simp [gapTurning,ha,not_lt.mpr hx.1,hx.2]
  have hsum : (∑k : Fin N, D.gapTurning k x)=D.gapTurning j x := by
    apply Finset.sum_eq_single j
    · intro k _ hkj
      exact D.gapTurning_eq_zero_other hkj ⟨(D.criticalRoot_mem j).1.le.trans hx.1,hx.2.le⟩
    · simp
  rw [D.criticalEdgeAngle_eq,if_neg hx0,hsum,hown]
  ring

theorem criticalEdgeAngle_negative {x : ℝ} (hx : x<0) :
    schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent x= -Real.pi/2 := by
  rw [D.criticalEdgeAngle_eq,if_pos hx]
  have hs : (∑j : Fin N, D.gapTurning j x)=0 :=
    Finset.sum_eq_zero (fun j _ => D.gapTurning_eq_zero_of_before j (hx.trans (D.left_pos j)))
  rw [hs]
  ring

theorem criticalPrevertex_free_left (j : Fin N) :
    ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo (D.left j) (D.criticalRoot j) := by
  intro u hu
  cases u with
  | none => have h:=D.left_pos j; simp only [criticalPrevertex] at hu; linarith [hu.1]
  | some u =>
    obtain ⟨k,i⟩ := u
    by_cases hkj : k=j
    · subst k
      fin_cases i <;> simp [criticalPrevertex] at hu
      linarith [(D.criticalRoot_mem j).2,hu.2]
    · rcases lt_or_gt_of_ne hkj with hlo|hhi
      · have h := (D.criticalPrevertex_some_mem k i).2.trans_lt (D.separated k j hlo)
        linarith [hu.1]
      · have h := (D.separated j k hhi).trans_le (D.criticalPrevertex_some_mem k i).1
        linarith [hu.2,(D.criticalRoot_mem j).2]

theorem criticalPrevertex_free_right (j : Fin N) :
    ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo (D.criticalRoot j) (D.right j) := by
  intro u hu
  cases u with
  | none =>
    have h:=(D.left_pos j).trans (D.criticalRoot_mem j).1
    simp only [criticalPrevertex] at hu
    linarith [hu.1]
  | some u =>
    obtain ⟨k,i⟩ := u
    by_cases hkj : k=j
    · subst k
      fin_cases i <;> simp [criticalPrevertex] at hu
      linarith [(D.criticalRoot_mem j).1,hu.1]
    · rcases lt_or_gt_of_ne hkj with hlo|hhi
      · have h := (D.criticalPrevertex_some_mem k i).2.trans_lt (D.separated k j hlo)
        linarith [hu.1,(D.criticalRoot_mem j).1]
      · have h := (D.separated j k hhi).trans_le (D.criticalPrevertex_some_mem k i).1
        linarith [hu.2]

#print axioms gapTurning_eq_sum
#print axioms criticalEdgeAngle_eq
#print axioms gapTurning_eq_zero_of_before
#print axioms gapTurning_eq_zero_of_after
#print axioms gapTurning_eq_zero_other
#print axioms criticalEdgeAngle_left
#print axioms criticalEdgeAngle_right
#print axioms criticalEdgeAngle_negative
#print axioms criticalPrevertex_free_left
#print axioms criticalPrevertex_free_right

end Cantor.InverseSpectral.Realization.FiniteGapData
