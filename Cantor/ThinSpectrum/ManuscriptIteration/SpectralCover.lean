module

public import Cantor.ThinSpectrum.ManuscriptIteration.Limit
public import Cantor.ThinSpectrum.BandCount.SpectralCover
public import Cantor.ThinSpectrum.Inflation

/-! # The literal recursion supplies its actual spectral covers

The strict first increment in every tail improves the weak manuscript
tail bound enough for the genuine perturbation theorem. Total spectral
measure bounds every actual elliptic interval. The canonical finite-edge
cover then covers the actual whole-line spectrum. The final inflation
adapts the attributed project proof in Inflation to its exact needed
hypothesis norm(q-U) < delta/2.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.ThinSpectrum.ManuscriptIteration

open Set Filter MeasureTheory Cantor.Operators
open scoped Topology BoundedContinuousFunction

theorem norm_limit_sub_lt (a : ℝ) (ha : 0<a) (n : ℕ) :
    ‖limitPotential a ha-(sequence a ha n).potential‖<2*(sequence a ha n).error := by
  have htail := norm_limit_sub_le a ha (n+1)
  have hhalf := error_halving a ha n
  have hinc := increment_norm_lt a ha n
  have hnorm : ‖limitPotential a ha-(sequence a ha n).potential‖≤
      ‖limitPotential a ha-(sequence a ha (n+1)).potential‖+‖increment a ha n‖ := by
    calc
      _=‖(limitPotential a ha-(sequence a ha (n+1)).potential)+increment a ha n‖ := by
        congr 1
        dsimp only [increment]
        abel
      _≤_ := norm_add_le _ _
  linarith

theorem periodic_cover_of_spectral_measure (V : ℝ→ᵇℝ) {T R delta : ℝ}
    (hT : 0<T) (hper : Function.Periodic (V : ℝ→ℝ) T) (hR : 0≤R) (hd : 0≤delta)
    (hm : volume (schrodingerSpectrum V∩Icc (-R) R)≤ENNReal.ofReal delta) :
    ∃S : Finset ℝ,(S.card : ℝ)≤3+((2*T)/Real.pi)*Real.sqrt (R+‖V‖) ∧
      ∀E∈schrodingerSpectrum V∩Icc (-R) R,∃s∈S,E∈Icc s (s+delta) := by
  apply BandCount.exists_spectral_interval_cover V hT hper hR hd
  intro x y hxy hwindow helliptic
  have hsub : Ioo x y⊆schrodingerSpectrum V∩Icc (-R) R := by
    intro E hE
    exact ⟨(mem_schrodingerSpectrum_iff_abs_trace_le_two V hT hper).mpr (helliptic E hE).le,hwindow hE⟩
  have hb := (measure_mono hsub).trans hm
  rw [Real.volume_Ioo] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hd).mp hb

theorem normalized_cover_inflation_half {q U : ℝ→ᵇℝ} {T : ℝ}
    (hq : ‖q‖≤1/4) (hnear : ‖q-U‖<coverScale T/2) (S : Finset ℝ)
    (hcover : ∀E∈schrodingerSpectrum U∩Icc (-3) 3,∃s∈S,E∈Icc s (s+coverScale T)) :
    ∀E∈schrodingerSpectrum (normalizedPotential q)∩Icc 0 1,∃s∈S,
      E∈Icc (s-coverScale T/2-spectralMinimum q)
        (s-coverScale T/2-spectralMinimum q+2*coverScale T) := by
  intro E hE
  have hm : |spectralMinimum q|≤1/4 := (abs_spectralMinimum_le_norm q).trans hq
  have hqspec : E+spectralMinimum q∈schrodingerSpectrum q :=
    (mem_schrodingerSpectrum_sub_const_iff q (spectralMinimum q) E).mp hE.1
  have hdelta := coverScale_pos T
  have hdeltale := coverScale_le_one T
  obtain ⟨E',hE',hdist⟩ := exists_schrodingerSpectrum_near_of_norm_sub_lt q U hqspec hnear
  have hdiff := abs_lt.mp hdist
  have hmlo := (abs_le.mp hm).1
  have hmhi := (abs_le.mp hm).2
  have hwindow : E'∈Icc (-3 : ℝ) 3 := by
    constructor <;> linarith [hE.2.1,hE.2.2,hdiff.1,hdiff.2]
  obtain ⟨s,hs,hsE⟩ := hcover E' ⟨hE',hwindow⟩
  exact ⟨s,hs,by linarith [hsE.1,hsE.2,hdiff.1,hdiff.2],
    by linarith [hsE.1,hsE.2,hdiff.1,hdiff.2]⟩

#print axioms norm_limit_sub_lt
#print axioms periodic_cover_of_spectral_measure
#print axioms normalized_cover_inflation_half

end Cantor.ThinSpectrum.ManuscriptIteration
