module

public import Cantor.ThinSpectrum.PeriodicConcatenation
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Explicit long periodic block concatenations

The new period is ℓ(n+2)T. Each of the ℓ prescribed potentials occupies n+1
whole cells, with room for continuous connections. The choice of this sequence
of integer-multiple periods is sufficient for the manuscript's existential
approximation sequence.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set
open scoped BoundedContinuousFunction

def blockWidth (n : ℕ) (T : ℝ) : ℝ := ((n:ℝ)+2)*T
def blockStart (n : ℕ) (T : ℝ) (j : ℕ) : ℝ := (j:ℝ)*blockWidth n T+T/2
def blockEnd (n : ℕ) (T : ℝ) (j : ℕ) : ℝ := blockStart n T j+((n:ℝ)+1)*T
def blockPeriod (ell n : ℕ) (T : ℝ) : ℝ := (ell:ℝ)*blockWidth n T

theorem blockWidth_pos (n : ℕ) {T : ℝ} (hT : 0 < T) : 0 < blockWidth n T := by
  unfold blockWidth
  positivity

theorem block_layout_disjoint (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Pairwise fun i j : ℕ => Disjoint
      (Ioo (blockStart n T i-T/4) (blockEnd n T i+T/4))
      (Ioo (blockStart n T j-T/4) (blockEnd n T j+T/4)) := by
  have hord {i j : ℕ} (hij : i<j) : blockEnd n T i+T/4 ≤ blockStart n T j-T/4 := by
    have hcast : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hij
    have hm := mul_le_mul_of_nonneg_right hcast (blockWidth_pos n hT).le
    dsimp only [blockStart,blockEnd]
    have hw : blockWidth n T=((n:ℝ)+2)*T := rfl
    nlinarith
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have hh := hord h
    linarith [hxi.2,hxj.1]
  · have hh := hord h
    linarith [hxj.2,hxi.1]

theorem block_layout_left (n j : ℕ) {T : ℝ} (hT : 0 < T) :
    0 ≤ blockStart n T j-T/4 := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hm := mul_nonneg hj (blockWidth_pos n hT).le
  dsimp only [blockStart]
  linarith

theorem block_layout_right {ell : ℕ} (n : ℕ) {T : ℝ} (hT : 0 < T) (j : Fin ell) :
    blockEnd n T j.val+T/4 ≤ blockPeriod ell n T := by
  have hcast : (j.val:ℝ)+1 ≤ (ell:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr j.isLt
  have hm := mul_le_mul_of_nonneg_right hcast (blockWidth_pos n hT).le
  dsimp only [blockEnd,blockStart,blockPeriod]
  have hw : blockWidth n T=((n:ℝ)+2)*T := rfl
  nlinarith

theorem exists_long_block_concatenation (V : ℝ →ᵇ ℝ) {ell : ℕ} (hell : 0 < ell)
    (W : Fin ell → ℝ →ᵇ ℝ) {T epsilon : ℝ} (hT : 0 < T) (_hepsilon : 0 < epsilon)
    (hper : Function.Periodic (V : ℝ → ℝ) T) (hclose : ∀ j, ‖W j-V‖ < epsilon)
    (n : ℕ) :
    ∃ U : ℝ →ᵇ ℝ, Function.Periodic (U : ℝ → ℝ) (blockPeriod ell n T) ∧
      ‖U-V‖ < epsilon ∧ ∀ j : Fin ell,
      EqOn U (W j) (Icc (blockStart n T j.val) (blockEnd n T j.val)) := by
  classical
  let j0 : Fin ell := ⟨0,hell⟩
  have hn : (Finset.univ : Finset (Fin ell)).Nonempty := ⟨j0,Finset.mem_univ _⟩
  let D := Finset.univ.sup' hn (fun j => ‖W j-V‖)
  have hDle (j : Fin ell) : ‖W j-V‖ ≤ D := by
    dsimp only [D]
    exact Finset.le_sup' (fun j => ‖W j-V‖) (Finset.mem_univ j)
  have hD : 0 ≤ D := (norm_nonneg (W j0-V)).trans (hDle j0)
  have hDlt : D < epsilon := (Finset.sup'_lt_iff hn).mpr (fun j _ => hclose j)
  have hbound (j : Fin ell) (x : ℝ) : ‖W j x-V x‖ ≤ D :=
    ((W j-V).norm_coe_le_norm x).trans (hDle j)
  have hL : 0 < blockPeriod ell n T := mul_pos (by exact_mod_cast hell) (blockWidth_pos n hT)
  have hperL : Function.Periodic (V : ℝ → ℝ) (blockPeriod ell n T) := by
    have hh := hper.nat_mul (ell*(n+2))
    convert hh using 1
    dsimp [blockPeriod,blockWidth]
    push_cast
    ring
  obtain ⟨U,hUp,hUn,hUeq⟩ := exists_periodic_concatenation V W (a := fun j => blockStart n T j.val)
    (b := fun j => blockEnd n T j.val) (by positivity : 0 < T/4) hD hL hperL
    (fun i j hij => block_layout_disjoint n hT (Fin.val_injective.ne hij))
    (fun j => block_layout_left n j.val hT) (block_layout_right n hT) hbound
  exact ⟨U,hUp,hUn.trans_lt hDlt,hUeq⟩

#print axioms block_layout_disjoint
#print axioms exists_long_block_concatenation

end Cantor.ThinSpectrum
