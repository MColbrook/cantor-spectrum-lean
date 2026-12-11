module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.FiniteBudget

/-! # Constructed corrected finite spectra with the original gap budget

Every increasing selection of slits of an actual finite spectrum has a
genuine corrected finite physical spectrum with exactly those positions
and heights. Its total physical gap length is at most that of the source.
The realization and budget theorems impose no analytic transition premise.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped BigOperators

theorem exists_actual_retained_gap_budget {M N : ℕ} (G : FiniteGapData M)
    (e : Fin N → Fin M) (he : StrictMono e) :
    ∃ K : FiniteGapData N,
      (∀ j, K.finiteSlitBase j = G.finiteSlitBase (e j)) ∧
      (∀ j, K.finiteSlitHeight j = G.finiteSlitHeight (e j)) ∧
      BijOn K.finiteQuasimomentumExtension upperHalfPlaneSet (retainedComb G e he).domain ∧
      (∑ j : Fin N, (K.right j-K.left j)) ≤
        ∑ j : Fin M, (G.right j-G.left j) := by
  obtain ⟨K,hbase,hheight,hKU,_⟩ := exists_actual_retained_transition G e he
  exact ⟨K,hbase,hheight,hKU,
    actual_corrected_gap_width_budget G K e he.injective hbase hheight⟩

#print axioms exists_actual_retained_gap_budget

end Cantor.InverseSpectral.Comb
