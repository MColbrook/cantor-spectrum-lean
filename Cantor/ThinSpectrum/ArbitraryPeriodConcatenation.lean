module

public import Cantor.ThinSpectrum.BlockConcatenation

/-! # Long blocks in any sufficiently long prescribed period

The base potential fills the unused end of the period cell. Only the local
block potentials need the common auxiliary period T; the complete new period
L can be any period of the original base potential that contains the blocks.
This removes a divisibility restriction in the quoted DFL approximation.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum

open Set
open scoped BoundedContinuousFunction

theorem exists_padded_long_block_concatenation (V : ℝ→ᵇℝ) {ell : ℕ} (hell : 0<ell)
    (W : Fin ell→ℝ→ᵇℝ) {T epsilon L : ℝ} (hT : 0<T)
    (hperL : Function.Periodic (V:ℝ→ℝ) L) (hclose : ∀ j, ‖W j-V‖<epsilon)
    (n : ℕ) (hfits : blockPeriod ell n T≤L) :
    ∃ U : ℝ→ᵇℝ, Function.Periodic (U:ℝ→ℝ) L ∧ ‖U-V‖<epsilon ∧
      ∀ j : Fin ell, EqOn U (W j) (Icc (blockStart n T j.val) (blockEnd n T j.val)) := by
  classical
  let j0 : Fin ell := ⟨0,hell⟩
  have hn : (Finset.univ : Finset (Fin ell)).Nonempty := ⟨j0,Finset.mem_univ _⟩
  let D := Finset.univ.sup' hn (fun j => ‖W j-V‖)
  have hDle (j : Fin ell) : ‖W j-V‖≤D :=
    Finset.le_sup' (fun j => ‖W j-V‖) (Finset.mem_univ j)
  have hD : 0≤D := (norm_nonneg (W j0-V)).trans (hDle j0)
  have hDlt : D<epsilon := (Finset.sup'_lt_iff hn).mpr (fun j _ => hclose j)
  have hbound (j : Fin ell) (x : ℝ) : ‖W j x-V x‖≤D :=
    ((W j-V).norm_coe_le_norm x).trans (hDle j)
  have hL : 0<L := (mul_pos (by exact_mod_cast hell) (blockWidth_pos n hT)).trans_le hfits
  obtain ⟨U,hUp,hUn,hUeq⟩ := exists_periodic_concatenation V W
    (a := fun j => blockStart n T j.val) (b := fun j => blockEnd n T j.val)
    (by positivity : 0<T/4) hD hL hperL
    (fun i j hij => block_layout_disjoint n hT (Fin.val_injective.ne hij))
    (fun j => block_layout_left n j.val hT)
    (fun j => (block_layout_right n hT j).trans hfits) hbound
  exact ⟨U,hUp,hUn.trans_lt hDlt,hUeq⟩

#print axioms exists_padded_long_block_concatenation

end Cantor.ThinSpectrum
