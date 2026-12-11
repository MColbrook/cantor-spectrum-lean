module

public import Cantor.InverseSpectral.InfiniteAbel.CriticalLocation
public import Cantor.InverseSpectral.InfiniteAbel.CompactGap
public import Cantor.InverseSpectral.InfiniteAbel.NegativePoleGreenReferences

/-! # The selected genuine Green references enumerate every actual critical point

Actual Cauchy strict monotonicity proves uniqueness in each reciprocal
gap. Exact Kelvin critical transport returns to physical coordinates.
Every critical point is a positive real resolvent point and therefore
belongs to one actual complementary gap. Its already constructed genuine
critical maximum is the unique critical point there. No enumeration or
uniqueness field is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem physicalGreen_critical_unique_in_gap (j : ℕ) {p q : ℝ}
    (hp : p∈(enum j).carrier) (hq : q∈(enum j).carrier)
    (hpcrit : fderiv ℝ (originalDenjoyGreen D (-1)) (p : ℂ)=0)
    (hqcrit : fderiv ℝ (originalDenjoyGreen D (-1)) (q : ℂ)=0) : p=q := by
  obtain ⟨mu,hmu⟩ := exists_actual_original_compact_harmonic_measure enum D labels ha hb hE hmin hU hk hk1 hden
  have ha0 := hmin.2 (enum j).left_mem
  have hp0 : 0≤p := ha0.trans hp.1.le
  have hq0 : 0≤q := ha0.trans hq.1.le
  have hpΩ : (p : ℂ)∈(realCarrier E)ᶜ := fun h=>(enum j).not_mem hp h.2
  have hqΩ : (q : ℂ)∈(realCarrier E)ᶜ := fun h=>(enum j).not_mem hq h.2
  have hnotPole {t : ℝ} (ht : 0≤t) : (t : ℂ)≠-1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [ofReal_re,neg_re,one_re] at hre
    linarith
  have hpK := (physicalGreen_critical_iff_compact enum D labels ha hb hE hmin hU hk hk1 hden hpΩ (hnotPole hp0)).mp hpcrit
  have hqK := (physicalGreen_critical_iff_compact enum D labels ha hb hE hmin hU hk hk1 hden hqΩ (hnotPole hq0)).mp hqcrit
  have hpK' : fderiv ℝ (originalKelvinGreen D) (spectralCompactification p : ℂ)=0 := by
    simpa only [spectralCompactification,ofReal_inv,ofReal_add,ofReal_one] using! hpK
  have hqK' : fderiv ℝ (originalKelvinGreen D) (spectralCompactification q : ℂ)=0 := by
    simpa only [spectralCompactification,ofReal_inv,ofReal_add,ofReal_one] using! hqK
  have hEq := originalKelvinGreen_critical_unique_in_gap enum D labels ha hb hE hmin hU hk hk1 hden hmu
    (compactified_gap_disjoint hmin (enum j)) (mem_compactified_gap hmin (enum j) hp)
    (mem_compactified_gap hmin (enum j) hq) hpK' hqK'
  exact spectralCompactification_injective p q hEq

theorem physicalGreen_critical_eq_reference (j : ℕ) {p : ℝ} (hp : p∈(enum j).carrier)
    (hpcrit : fderiv ℝ (originalDenjoyGreen D (-1)) (p : ℂ)=0) :
    p=negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j := by
  have hs := negativePoleGreenReference_spec enum D labels ha hb hE hmin hU hk hk1 hden j
  exact physicalGreen_critical_unique_in_gap enum D labels ha hb hE hmin hU hk hk1 hden j hp hs.1 hpcrit hs.2.2.2

theorem exists_reference_of_physicalGreen_critical {q : ℂ} (hq : q∈(realCarrier E)ᶜ) (hqP : q≠-1)
    (hcrit : fderiv ℝ (originalDenjoyGreen D (-1)) q=0) :
    ∃j : ℕ,q=(negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ) := by
  have hLoc := physicalGreen_critical_positive_real enum D labels ha hb hE hmin hU hk hk1 hden hq hqP hcrit
  have hqR : q=(q.re : ℂ) := Complex.ext (by simp) (by simp [hLoc.1])
  have hqE : q.re∉E := fun h=>hq ⟨hLoc.1,h⟩
  obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hLoc.2.le hqE
  obtain ⟨j,hj⟩ := enum.surjective g
  rw [← hj] at hg
  have hcritR : fderiv ℝ (originalDenjoyGreen D (-1)) (q.re : ℂ)=0 := by rw [← hqR];exact hcrit
  have hEq := physicalGreen_critical_eq_reference enum D labels ha hb hE hmin hU hk hk1 hden j hg hcritR
  exact ⟨j,hqR.trans (congrArg Complex.ofReal hEq)⟩

theorem physicalGreen_critical_iff_reference {q : ℂ} (hq : q∈(realCarrier E)ᶜ) (hqP : q≠-1) :
    fderiv ℝ (originalDenjoyGreen D (-1)) q=0 ↔
      ∃j : ℕ,q=(negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ) := by
  constructor
  · exact exists_reference_of_physicalGreen_critical enum D labels ha hb hE hmin hU hk hk1 hden hq hqP
  · rintro ⟨j,rfl⟩
    exact (negativePoleGreenReference_spec enum D labels ha hb hE hmin hU hk hk1 hden j).2.2.2

#print axioms physicalGreen_critical_unique_in_gap
#print axioms physicalGreen_critical_eq_reference
#print axioms exists_reference_of_physicalGreen_critical
#print axioms physicalGreen_critical_iff_reference

end Cantor.InverseSpectral.InfiniteAbel
