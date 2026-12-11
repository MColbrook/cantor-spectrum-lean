module

public import Cantor.MainAssembly.GapSelections
public import Cantor.InverseSpectral.Realization.FiniteRealization

/-! # The finite and empty gap cases of the full inverse proposition

Every homogeneous closed set in the paper's class with finitely many actual
complementary gaps is realized unconditionally. The exact actual spectral
set, all-vector PVM pure AC, Bohr almost periodicity and original total-gap
norm bound are proved. The general infinite-gap case remains separate.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory Cantor.Operators Cantor.InverseSpectral.Realization
open scoped BoundedContinuousFunction BigOperators

theorem finite_gap_data_realization {N : ℕ} (D : FiniteGapData N) :
    ∃ w : ℝ→ᵇℝ, Cantor.BohrAlmostPeriodic w ∧ HasPurelyAbsolutelyContinuousSpectrum w ∧
      schrodingerSpectrum w=D.finiteBands ∧ ‖w‖≤∑ j : Fin N, (D.right j-D.left j) := by
  obtain ⟨w,hwAP,hwS,hwAC,hwnorm⟩ := D.exists_actual_finite_realization
  exact ⟨w,hwAP,hwAC,hwS,hwnorm⟩

theorem inverse_spectral_realization_of_finite_gaps (E : Set ℝ)
    [Finite (ComplementaryGap E)] (hclosed : IsClosed E) (hmin : IsLeast E 0)
    (hunbounded : ¬BddAbove E) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    ∃ w : ℝ→ᵇℝ, Cantor.BohrAlmostPeriodic w ∧ HasPurelyAbsolutelyContinuousSpectrum w ∧
      schrodingerSpectrum w=E ∧ ‖w‖≤∑' g : ComplementaryGap E, g.width := by
  classical
  letI : Fintype (ComplementaryGap E) := Fintype.ofFinite _
  let S : Finset (ComplementaryGap E) := Finset.univ
  obtain ⟨D,e,hleft,hright⟩ := ComplementaryGap.exists_finiteGapData hmin hkappa hden S
  have hbands : D.finiteBands=E := by
    ext x
    constructor
    · intro hx
      by_contra hn
      obtain ⟨g,hgx⟩ := ComplementaryGap.exists_gap_of_not_mem hclosed hmin.1 hunbounded hx.1 hn
      obtain ⟨i,hi⟩ := e.surjective ⟨g,Finset.mem_univ _⟩
      apply hx.2
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [hleft i,hright i,hi]
      exact hgx
    · intro hx
      refine ⟨hmin.2 hx,?_⟩
      intro hgap
      obtain ⟨i,hi⟩ := mem_iUnion.mp hgap
      apply (e i).val.not_mem ?_ hx
      simpa only [hleft i,hright i] using hi
  have hsum : (∑ i : Fin S.card, (D.right i-D.left i))=
      ∑' g : ComplementaryGap E, g.width := by
    calc
      _ = ∑ i : Fin S.card, (e i).val.width := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hleft i,hright i]
      _ = ∑ g : S, g.val.width := e.sum_comp (fun g : S => g.val.width)
      _ = _ := by simp [S,tsum_fintype]
  obtain ⟨w,hwAP,hwAC,hwS,hwnorm⟩ := finite_gap_data_realization D
  exact ⟨w,hwAP,hwAC,hwS.trans hbands,hsum ▸ hwnorm⟩

#print axioms finite_gap_data_realization
#print axioms inverse_spectral_realization_of_finite_gaps

end Cantor.MainAssembly
