module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenHarmonic

/-! # Actual zero factors for spectral divisor endpoints

A pole on the original spectral set is never admitted by any genuine
finite-prefix domain. Its constructed Green kernel is identically zero.
Consequently every real divisor pole, including a spectral endpoint,
has an actual harmonic upper-half-plane Green kernel; endpoint factors
will be the constant one, rather than an omitted divisor case.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)

include ha hb

theorem originalDenjoyGreen_zero_of_pole_mem (hmin : IsLeast E 0) {p : ℝ} (hp : p ∈ E) (z : ℂ) :
    originalDenjoyGreen D p z = 0 := by
  have hzero (n : ℕ) : originalGreenStage D p n z = 0 := by
    have hnot : (p : ℂ) ∉ (D n).unboundedDenjoyDomain := by
      intro h
      exact h ⟨by simp, labeled_prefix_bands_contains_original hmin enum D labels ha hb n hp⟩
    exact ite_eq_right hnot
  simp only [originalDenjoyGreen, hzero, ciSup_const]

theorem harmonicOnNhd_originalGreen_upper (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1)) (p : ℝ) :
    HarmonicOnNhd (originalDenjoyGreen D p) upperHalfPlaneSet := by
  by_cases hp : p ∈ E
  · have heq : originalDenjoyGreen D p = fun _ : ℂ => (0 : ℝ) :=
      funext (originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hp)
    rw [heq]
    exact harmonicOnNhd_const 0
  · have hpΩ : (p : ℂ) ∈ (realCarrier E)ᶜ := fun h => hp h.2
    apply (harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden hpΩ).mono
    intro z hz
    refine ⟨fun h => (ne_of_gt hz) h.1, ?_⟩
    intro heq
    have him := congrArg Complex.im heq
    simp only [ofReal_im] at him
    exact (ne_of_gt hz) him

#print axioms originalDenjoyGreen_zero_of_pole_mem
#print axioms harmonicOnNhd_originalGreen_upper

end Cantor.InverseSpectral.InfiniteAbel
