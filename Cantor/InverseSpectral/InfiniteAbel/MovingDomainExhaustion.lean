module

public import Cantor.InverseSpectral.InfiniteAbel.MovingFiniteCoordinateModulus

/-! # Actual Denjoy domain exhaustion from convergent moving gap endpoints

Each original physical gap is approximated by a genuine gap of the finite
spectrum. Every compact interior neighborhood is then eventually disjoint
from the moving finite carrier. Off the real axis and on the negative
half-line this follows directly from the actual finite-band definition.
No inclusion or homogeneity of the finite spectra is required.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem eventually_moving_domain_neighborhood {E : Set ℝ} (hE : IsClosed E)
    (hmin : IsLeast E 0) (hU : ¬BddAbove E) {N : ℕ → ℕ} (D : ∀ n, FiniteGapData (N n))
    (hgap : ∀ g : ComplementaryGap E, ∃ i : ∀ n, Fin (N n),
      Tendsto (fun n => (D n).left (i n)) atTop (𝓝 g.left) ∧
        Tendsto (fun n => (D n).right (i n)) atTop (𝓝 g.right)) :
    ∀ z ∈ (realCarrier E)ᶜ, ∃ r > 0, ball z (2*r) ⊆ (realCarrier E)ᶜ ∧
      ∀ᶠ n in atTop, ball z (2*r) ⊆ (realCarrier (D n).finiteBands)ᶜ := by
  intro z hz
  have hΩ : IsOpen (realCarrier E)ᶜ := (isClosed_realCarrier hE).isOpen_compl
  have hchoose (U : Set ℂ) (hUopen : IsOpen U) (hzU : z ∈ U)
      (hlate : ∀ᶠ n in atTop, U ⊆ (realCarrier (D n).finiteBands)ᶜ) :
      ∃ r > 0, ball z (2*r) ⊆ (realCarrier E)ᶜ ∧
        ∀ᶠ n in atTop, ball z (2*r) ⊆ (realCarrier (D n).finiteBands)ᶜ := by
    obtain ⟨rho, hrho, hball⟩ := Metric.isOpen_iff.mp (hΩ.inter hUopen) z ⟨hz, hzU⟩
    refine ⟨rho/2, half_pos hrho, ?_, ?_⟩
    · rw [show 2*(rho/2) = rho by ring]
      exact fun w hw => (hball hw).1
    · filter_upwards [hlate] with n hn
      rw [show 2*(rho/2) = rho by ring]
      exact fun w hw => hn (hball hw).2
  by_cases him : z.im = 0
  · by_cases hre : z.re < 0
    · apply hchoose {w : ℂ | w.re < 0} (isOpen_lt Complex.continuous_re continuous_const) hre
      exact Eventually.of_forall (fun n w hw hwin => not_lt_of_ge hwin.2.1 hw)
    · have hnot : z.re ∉ E := fun hx => hz ⟨him, hx⟩
      obtain ⟨g, hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU (le_of_not_gt hre) hnot
      obtain ⟨i, ha, hb⟩ := hgap g
      let a : ℝ := (g.left+z.re)/2
      let b : ℝ := (z.re+g.right)/2
      have hga : g.left < a := by dsimp only [a]; linarith [hg.1]
      have haz : a < z.re := by dsimp only [a]; linarith [hg.1]
      have hzb : z.re < b := by dsimp only [b]; linarith [hg.2]
      have hbg : b < g.right := by dsimp only [b]; linarith [hg.2]
      apply hchoose {w : ℂ | w.re ∈ Ioo a b} (isOpen_Ioo.preimage Complex.continuous_re) ⟨haz, hzb⟩
      filter_upwards [(tendsto_order.mp ha).2 a hga, (tendsto_order.mp hb).1 b hbg] with n hn hn'
      intro w hw hwin
      exact hwin.2.2 (mem_iUnion.mpr ⟨i n, ⟨hn.trans hw.1, hw.2.trans hn'⟩⟩)
  · apply hchoose {w : ℂ | w.im ≠ 0}
      (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl him
    exact Eventually.of_forall (fun n w hw hwin => hw hwin.1)

theorem locally_eventually_harmonic_moving_coordinate {E : Set ℝ} (hE : IsClosed E)
    (hmin : IsLeast E 0) (hU : ¬BddAbove E) {N : ℕ → ℕ} (D : ∀ n, FiniteGapData (N n))
    (hgap : ∀ g : ComplementaryGap E, ∃ i : ∀ n, Fin (N n),
      Tendsto (fun n => (D n).left (i n)) atTop (𝓝 g.left) ∧
        Tendsto (fun n => (D n).right (i n)) atTop (𝓝 g.right)) (j : ∀ n, Fin (N n)) :
    ∀ z ∈ (realCarrier E)ᶜ, ∃ r > 0, ball z (2*r) ⊆ (realCarrier E)ᶜ ∧
      ∃ n0 : ℕ, ∀ n, HarmonicOnNhd ((D (n+n0)).normalizedHarmonicCoordinate (j (n+n0))) (ball z (2*r)) := by
  intro z hz
  obtain ⟨r, hr, hsub, hlate⟩ := eventually_moving_domain_neighborhood hE hmin hU D hgap z hz
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp hlate
  refine ⟨r, hr, hsub, n0, fun n => ?_⟩
  exact ((D (n+n0)).harmonicOnNhd_normalizedHarmonicCoordinate (j (n+n0))).mono
    (hn0 (n+n0) (Nat.le_add_left n0 n))

#print axioms eventually_moving_domain_neighborhood
#print axioms locally_eventually_harmonic_moving_coordinate

end Cantor.InverseSpectral.InfiniteAbel
