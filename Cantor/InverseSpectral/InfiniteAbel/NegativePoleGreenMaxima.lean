module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenPositive
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseDivisorBudget
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Genuine per-gap maxima of the Green function with physical pole -1

The actual Kelvin Green positivity implies strict positivity of G(-1,x)
inside every original physical gap. Actual zero endpoint values and
continuity construct a positive interior maximum, with real derivative
zero. These are Green-pole reference points, distinct from the Martin
critical points used for the slit heights. Uniqueness, simplicity and
the full complex critical-point identity are not asserted here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

theorem exists_positive_gap_maximizer {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a = 0) (hb : f b = 0)
    (hp : ∀ x ∈ Ioo a b, 0 < f x) :
    ∃ c ∈ Ioo a b, 0 < f c ∧ (∀ x ∈ Icc a b, f x ≤ f c) ∧ deriv f c = 0 := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf
  have hmid : (a+b)/2 ∈ Ioo a b := by constructor <;> linarith
  have hcpos : 0 < f c := (hp _ hmid).trans_le (hmax (Ioo_subset_Icc_self hmid))
  have hca : a < c := by
    by_contra h
    have heq : c = a := le_antisymm (le_of_not_gt h) hc.1
    rw [heq, ha] at hcpos
    exact (lt_irrefl 0) hcpos
  have hcb : c < b := by
    by_contra h
    have heq : c = b := le_antisymm hc.2 (le_of_not_gt h)
    rw [heq, hb] at hcpos
    exact (lt_irrefl 0) hcpos
  refine ⟨c, ⟨hca, hcb⟩, hcpos, hmax, ?_⟩
  exact (hmax.isLocalMax (Icc_mem_nhds hca hcb)).deriv_eq_zero

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem originalGreen_negative_one_pos {x : ℝ} (hx0 : 0 ≤ x) (hxE : x ∉ E) :
    0 < originalDenjoyGreen D (-1) (x : ℂ) := by
  have hx1 : x+1 ≠ 0 := by linarith
  have hw : (spectralCompactification x : ℂ) ≠ 0 := by
    change (((x+1)⁻¹ : ℝ) : ℂ) ≠ 0
    exact_mod_cast inv_ne_zero hx1
  have hwΩ : (spectralCompactification x : ℂ) ∈ (realCarrier (compactSpectrum E))ᶜ := by
    intro h
    have h' := (mem_compactCarrier_iff_kelvinCoordinate hw).mp h
    rw [kelvinCoordinate_compactification] at h'
    exact hxE h'.2
  have hp := originalKelvinGreen_pos enum D labels ha hb hE hmin hU hk hk1 hden hwΩ
  change 0 < originalDenjoyGreen D (-1) (kelvinCoordinate (spectralCompactification x : ℂ)) at hp
  rw [kelvinCoordinate_compactification] at hp
  exact hp

theorem exists_originalGreen_gap_maximum (j : ℕ) :
    ∃ c ∈ Ioo (enum j).left (enum j).right,
      0 < originalDenjoyGreen D (-1) (c : ℂ) ∧
      (∀ x ∈ Icc (enum j).left (enum j).right,
        originalDenjoyGreen D (-1) (x : ℂ) ≤ originalDenjoyGreen D (-1) (c : ℂ)) ∧
      deriv (fun x : ℝ => originalDenjoyGreen D (-1) (x : ℂ)) c = 0 := by
  have hpΩ : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  apply exists_positive_gap_maximizer (enum j).left_lt_right
  · intro x hx
    have hx0 : 0 ≤ x := (hmin.2 (enum j).left_mem).trans hx.1
    have hne : (x : ℂ) ≠ ((-1 : ℝ) : ℂ) := by
      intro heq
      have hr := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at hr
      linarith
    exact ((continuousAt_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden hpΩ hne).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · exact originalDenjoyGreen_zero_on_original enum D labels ha hb hmin (-1) ⟨by simp, (enum j).left_mem⟩
  · exact originalDenjoyGreen_zero_on_original enum D labels ha hb hmin (-1) ⟨by simp, (enum j).right_mem⟩
  · intro x hx
    exact originalGreen_negative_one_pos enum D labels ha hb hE hmin hU hk hk1 hden
      ((hmin.2 (enum j).left_mem).trans hx.1.le) ((enum j).not_mem hx)

#print axioms exists_positive_gap_maximizer
#print axioms originalGreen_negative_one_pos
#print axioms exists_originalGreen_gap_maximum

end Cantor.InverseSpectral.InfiniteAbel
