module

public import Cantor.ThinSpectrum.Normalization
public import Cantor.ThinSpectrum.CoverNeighborhoods

/-! # Exact spectral-cover inflation and translation

The actual uniform perturbation estimate inflates width delta to 2 delta.
The same genuine spectral minimum used to normalize the potential translates
the intervals. The small norm bound places the relevant approximation inside
the fixed energy window [-3,3].
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set Cantor.Operators
open scoped BoundedContinuousFunction

theorem normalized_cover_inflation {q U : ℝ →ᵇ ℝ} {T : ℝ}
    (hq : ‖q‖ ≤ 1/4) (hnear : ‖q-U‖ < coverScale T/4) (S : Finset ℝ)
    (hcover : ∀ E∈schrodingerSpectrum U ∩ Icc (-3) 3, ∃ a∈S,
      E∈Icc a (a+coverScale T)) :
    ∀ E∈schrodingerSpectrum (normalizedPotential q) ∩ Icc 0 1, ∃ a∈S,
      E∈Icc (a-coverScale T/2-spectralMinimum q)
        (a-coverScale T/2-spectralMinimum q+2*coverScale T) := by
  intro E hE
  have hm : |spectralMinimum q| ≤ 1/4 := (abs_spectralMinimum_le_norm q).trans hq
  have hqspec : E+spectralMinimum q∈schrodingerSpectrum q :=
    (mem_schrodingerSpectrum_sub_const_iff q (spectralMinimum q) E).mp hE.1
  have hdelta := coverScale_pos T
  have hdeltale := coverScale_le_one T
  obtain ⟨E',hE',hdist⟩ := exists_schrodingerSpectrum_near_of_norm_sub_lt q U hqspec
    (show ‖q-U‖ < coverScale T/2 by linarith)
  have hdiff := abs_lt.mp hdist
  have hmlo := (abs_le.mp hm).1
  have hmhi := (abs_le.mp hm).2
  have hwindow : E'∈Icc (-3:ℝ) 3 := by
    constructor <;> linarith [hE.2.1,hE.2.2,hdiff.1,hdiff.2]
  obtain ⟨a,ha,haE⟩ := hcover E' ⟨hE',hwindow⟩
  refine ⟨a,ha,?_,?_⟩ <;> linarith [haE.1,haE.2,hdiff.1,hdiff.2]

#print axioms normalized_cover_inflation

end Cantor.ThinSpectrum
