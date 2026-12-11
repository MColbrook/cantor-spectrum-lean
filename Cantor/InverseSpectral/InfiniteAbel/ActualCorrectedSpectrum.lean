module

public import Cantor.InverseSpectral.InfiniteAbel.GapBudgetConvergence
public import Cantor.InverseSpectral.Comb.Symmetric.OriginalCorrectedLabels
public import Cantor.InverseSpectral.HomogeneousPW.CriticalGapAllocation
public import Cantor.Operators.UniformSpectrumLimit
public import Cantor.Operators.FiniteBandInclusion

/-! # Actual corrected spectral sets converge to the original spectrum

Exact retained physical endpoint convergence and the total original
summable gap budget prove approximation of every original spectral
point. Every exterior point is eventually excluded by a retained gap or
the fixed negative half-axis. The argument introduces no density or
uniform-homogeneity assumption for the corrected finite spectra.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.FiniteGapData
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

variable {E : Set ℝ} (d : OriginalCorrectedData E)

def shiftedCorrected (n : ℕ) : FiniteGapData (d.corrected_subsequence (n+1)) :=
  d.corrected (d.corrected_subsequence (n+1))

def shiftedLabels (n : ℕ) : Fin (d.corrected_subsequence (n+1)) ≃ Fin (d.corrected_subsequence (n+1)) :=
  d.labels (d.corrected_subsequence (n+1))

theorem sum_shifted_corrected_widths_le :
    ∀ n, ∑ j ∈ Finset.range (d.corrected_subsequence (n+1)),
      (extendedFiniteRight d.shiftedCorrected d.shiftedLabels n j-
        extendedFiniteLeft d.shiftedCorrected d.shiftedLabels n j) ≤
      ∑' j : ℕ, (d.enumeration j).width := by
  intro n
  rw [d.enumeration.tsum_eq (fun g => g.width), ← Fin.sum_univ_eq_sum_range]
  have heq : (∑ j : Fin (d.corrected_subsequence (n+1)),
      (extendedFiniteRight d.shiftedCorrected d.shiftedLabels n j.val-
        extendedFiniteLeft d.shiftedCorrected d.shiftedLabels n j.val)) =
      ∑ i : Fin (d.corrected_subsequence (n+1)), ((d.shiftedCorrected n).right i-(d.shiftedCorrected n).left i) := by
    calc
      _ = ∑ j : Fin (d.corrected_subsequence (n+1)),
          ((d.shiftedCorrected n).right (d.shiftedLabels n j)-
            (d.shiftedCorrected n).left (d.shiftedLabels n j)) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [extendedFiniteRight, extendedFiniteLeft, dif_pos j.isLt]
      _ = _ := (d.shiftedLabels n).sum_comp
        (fun i => (d.shiftedCorrected n).right i-(d.shiftedCorrected n).left i)
  rw [heq]
  exact d.corrected_budget _

theorem eventually_near_corrected_finiteBands (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    ∀ x∈E, ∀ r>0, ∀ᶠ n in atTop, ∃ y∈(d.shiftedCorrected n).finiteBands, |y-x|<r := by
  have hN : Tendsto (fun n => d.corrected_subsequence (n+1)) atTop atTop :=
    d.corrected_subsequence_strictMono.tendsto_atTop.comp
      (show StrictMono (fun n : ℕ => n+1) from fun i j hij => Nat.add_lt_add_right hij 1).tendsto_atTop
  apply eventually_approximate_of_gap_budget (fun n => d.corrected_subsequence (n+1)) hN
    (extendedFiniteLeft d.shiftedCorrected d.shiftedLabels)
    (extendedFiniteRight d.shiftedCorrected d.shiftedLabels)
    (fun j => (d.enumeration j).left) (fun j => (d.enumeration j).right)
    (fun n => (d.shiftedCorrected n).finiteBands) E (fun x hx => hmin.2 hx) ?_
    (hgap.comp_injective d.enumeration.injective) (extendedFiniteLeft_le_right _ _)
    (fun j => (d.tendsto_shifted_extended_finite_endpoints hE hmin hU j).1)
    (fun j => (d.tendsto_shifted_extended_finite_endpoints hE hmin hU j).2)
    d.sum_shifted_corrected_widths_le ?_ ?_
  · intro x hx j
    by_cases h : x ≤ (d.enumeration j).left
    · exact Or.inl h
    · right
      by_contra hb
      exact (d.enumeration j).not_mem ⟨lt_of_not_ge h, lt_of_not_ge hb⟩ hx
  · intro n j hj
    simp only [extendedFiniteLeft, extendedFiniteRight, dif_pos hj]
    exact ⟨(d.shiftedCorrected n).left_mem_finiteBands _, (d.shiftedCorrected n).right_mem_finiteBands _⟩
  · intro n x hx0 hxS
    have hxin : x ∈ ⋃ i, Ioo ((d.shiftedCorrected n).left i) ((d.shiftedCorrected n).right i) := by
      by_contra h
      exact hxS ⟨hx0, h⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxin
    let j := (d.shiftedLabels n).symm i
    refine ⟨j.val, j.isLt, ?_⟩
    simp only [extendedFiniteLeft, extendedFiniteRight, dif_pos j.isLt]
    change x ∈ Ioo ((d.shiftedCorrected n).left (d.shiftedLabels n j))
      ((d.shiftedCorrected n).right (d.shiftedLabels n j))
    simpa only [j, Equiv.apply_symm_apply] using hi

theorem eventually_avoid_corrected_finiteBands (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) :
    ∀ x∉E, ∃ r>0, ∀ᶠ n in atTop, Disjoint (Ioo (x-r) (x+r)) (d.shiftedCorrected n).finiteBands := by
  intro x hxE
  by_cases hx0 : 0 ≤ x
  · obtain ⟨g, hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hx0 hxE
    let j := d.enumeration.symm g
    have hxg : x ∈ Ioo (d.enumeration j).left (d.enumeration j).right := by
      simpa only [j, Equiv.apply_symm_apply] using hg
    let r := min (x-(d.enumeration j).left) ((d.enumeration j).right-x)/4
    have hr : 0<r := div_pos (lt_min (sub_pos.mpr hxg.1) (sub_pos.mpr hxg.2)) (by norm_num)
    have hrl : r < x-(d.enumeration j).left := by
      have hm := min_le_left (x-(d.enumeration j).left) ((d.enumeration j).right-x)
      dsimp only [r] at *
      linarith
    have hrr : r < (d.enumeration j).right-x := by
      have hm := min_le_right (x-(d.enumeration j).left) ((d.enumeration j).right-x)
      dsimp only [r] at *
      linarith
    have hends := d.tendsto_shifted_extended_finite_endpoints hE hmin hU j
    have hl := hends.1.eventually (gt_mem_nhds (show (d.enumeration j).left<x-r by linarith))
    have hu := hends.2.eventually (lt_mem_nhds (show x+r<(d.enumeration j).right by linarith))
    have hN : ∀ᶠ n in atTop, j<d.corrected_subsequence (n+1) := by
      have ht := d.corrected_subsequence_strictMono.tendsto_atTop.comp
        (show StrictMono (fun n : ℕ => n+1) from fun i k hik => Nat.add_lt_add_right hik 1).tendsto_atTop
      exact ht.eventually (eventually_gt_atTop j)
    refine ⟨r, hr, ?_⟩
    filter_upwards [hl, hu, hN] with n hn hn' hj
    apply disjoint_left.mpr
    intro y hy hyS
    have hla : (d.shiftedCorrected n).left (d.shiftedLabels n ⟨j,hj⟩)<x-r := by
      simp only [extendedFiniteLeft, dif_pos hj] at hn
      convert! hn using 1
    have hbr : x+r<(d.shiftedCorrected n).right (d.shiftedLabels n ⟨j,hj⟩) := by
      simp only [extendedFiniteRight, dif_pos hj] at hn'
      convert! hn' using 1
    exact hyS.2 (mem_iUnion.mpr ⟨d.shiftedLabels n ⟨j,hj⟩, by constructor <;> linarith [hy.1,hy.2]⟩)
  · have hx : x<0 := lt_of_not_ge hx0
    refine ⟨-x/2, div_pos (neg_pos.mpr hx) (by norm_num),
      Eventually.of_forall (fun n => disjoint_left.mpr (fun y hy hyS => ?_))⟩
    have hy0 : 0≤y := hyS.1
    linarith [hy.2]

theorem spectrum_of_uniform_corrected_limit (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (hgap : Summable (fun g : ComplementaryGap E => g.width))
    {V : ℝ →ᵇ ℝ}
    (hlim : Tendsto (fun n => (d.shiftedCorrected n).finiteTracePotential
      (physicalDirection (d.corrected_subsequence (n+1)))) atTop (𝓝 V)) :
    schrodingerSpectrum V = E := by
  exact schrodingerSpectrum_eq_of_uniform_limit V
    (fun n => (d.shiftedCorrected n).finiteTracePotential (physicalDirection (d.corrected_subsequence (n+1))))
    (fun n => (d.shiftedCorrected n).finiteBands) E hlim
    (fun n => (d.shiftedCorrected n).finiteTracePotential_spectrum_eq_finiteBands)
    (d.eventually_near_corrected_finiteBands hE hmin hU hgap)
    (d.eventually_avoid_corrected_finiteBands hE hmin hU)

#print axioms sum_shifted_corrected_widths_le
#print axioms eventually_near_corrected_finiteBands
#print axioms eventually_avoid_corrected_finiteBands
#print axioms spectrum_of_uniform_corrected_limit

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
