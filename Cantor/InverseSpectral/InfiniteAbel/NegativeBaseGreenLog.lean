module

public import Cantor.InverseSpectral.InfiniteAbel.UpperSlitRoot
public import Cantor.InverseSpectral.InfiniteAbel.NormalizedGreenLog
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicComposition

/-! # Actual Green logarithms normalized at the physical point -1

The square map sends the upper half-plane into the plane cut along the
nonnegative spectral ray. Actual harmonic conjugation of G(p,w²), with
normalization at w=i, constructs a logarithm normalized at physical -1.
The genuine upper slit root transports it back. Spectral endpoints give
the literal zero logarithm; no branch, factor or character is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))

include ha hb hE hmin hU hk hden

theorem harmonicOnNhd_originalGreen_square {p : ℝ} (hp0 : 0 ≤ p) :
    HarmonicOnNhd (fun w : ℂ => originalDenjoyGreen D p (w^2)) upperHalfPlaneSet := by
  by_cases hp : p ∈ E
  · have heq : (fun w : ℂ => originalDenjoyGreen D p (w^2)) = fun _ => 0 :=
      funext (fun w => originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hp (w^2))
    rw [heq]
    exact harmonicOnNhd_const 0
  · have hpΩ : (p : ℂ) ∈ (realCarrier E)ᶜ := fun h => hp h.2
    have hG := harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden hpΩ
    intro w hw
    have hnot := upper_square_not_mem_realRay hw
    have hmem : w^2 ∈ (realCarrier E)ᶜ \ {(p : ℂ)} := by
      refine ⟨fun h => hnot ⟨h.1, hmin.2 h.2⟩, ?_⟩
      intro heq
      change w^2 = (p : ℂ) at heq
      exact hnot (heq ▸ ⟨by simp, by exact_mod_cast hp0⟩)
    exact harmonicAt_comp_analyticAt (hG _ hmem) (analyticAt_id.pow 2)

def squareGreenLog (p : ℝ) (hp0 : 0 ≤ p) : ℂ → ℂ := by
  classical
  exact if p ∈ E then fun _ => 0 else Classical.choose (exists_normalized_holomorphic_greenLog
    (harmonicOnNhd_originalGreen_square enum D labels ha hb hE hmin hU hk hden hp0))

theorem squareGreenLog_spec (p : ℝ) (hp0 : 0 ≤ p) :
    AnalyticOnNhd ℂ (squareGreenLog enum D labels ha hb hE hmin hU hk hden p hp0) upperHalfPlaneSet ∧
      (∀ w ∈ upperHalfPlaneSet, (squareGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 w).re =
        -originalDenjoyGreen D p (w^2)) ∧
      squareGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 I =
        (-originalDenjoyGreen D p (-1) : ℝ) := by
  classical
  by_cases hp : p ∈ E
  · simp only [squareGreenLog, ite_eq_left hp]
    refine ⟨analyticOnNhd_const, fun z _ => ?_, ?_⟩ <;>
      rw [originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hp] <;> simp
  · simp only [squareGreenLog, ite_eq_right hp]
    have hs := Classical.choose_spec (exists_normalized_holomorphic_greenLog
      (harmonicOnNhd_originalGreen_square enum D labels ha hb hE hmin hU hk hden hp0))
    refine ⟨hs.1, hs.2.1, ?_⟩
    convert! hs.2.2 using 1 <;> simp only [Complex.I_sq]

def negativeBaseGreenLog (p : ℝ) (hp0 : 0 ≤ p) (z : ℂ) : ℂ :=
  squareGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 (upperSlitRoot z)

theorem negativeBaseGreenLog_spec (p : ℝ) (hp0 : 0 ≤ p) :
    AnalyticOnNhd ℂ (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p hp0) (realRay 0)ᶜ ∧
      (∀ z ∉ realRay 0, (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 z).re =
        -originalDenjoyGreen D p z) ∧
      negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 (-1) =
        (-originalDenjoyGreen D p (-1) : ℝ) := by
  have hs := squareGreenLog_spec enum D labels ha hb hE hmin hU hk hden p hp0
  refine ⟨fun z hz => (hs.1 _ (upperSlitRoot_mem_upper hz)).comp (analyticAt_upperSlitRoot hz),
    fun z hz => ?_, ?_⟩
  · change (squareGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 (upperSlitRoot z)).re = _
    rw [hs.2.1 _ (upperSlitRoot_mem_upper hz), upperSlitRoot_sq]
  · change squareGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 (upperSlitRoot (-1)) = _
    rw [upperSlitRoot_negative_one, hs.2.2]

theorem negativeBaseGreenLog_eq_zero_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp : p ∈ E) :
    negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 = fun _ => 0 := by
  classical
  funext z
  simp only [negativeBaseGreenLog, squareGreenLog, ite_eq_left hp]

def negativeBaseGreenFactor (p : ℝ) (hp0 : 0 ≤ p) (z : ℂ) : ℂ :=
  Complex.exp (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 z)

theorem negativeBaseGreenFactor_spec (p : ℝ) (hp0 : 0 ≤ p) :
    AnalyticOnNhd ℂ (negativeBaseGreenFactor enum D labels ha hb hE hmin hU hk hden p hp0) (realRay 0)ᶜ ∧
      (∀ z : ℂ, negativeBaseGreenFactor enum D labels ha hb hE hmin hU hk hden p hp0 z ≠ 0) ∧
      (∀ z ∉ realRay 0, ‖negativeBaseGreenFactor enum D labels ha hb hE hmin hU hk hden p hp0 z‖ =
        Real.exp (-originalDenjoyGreen D p z)) ∧
      negativeBaseGreenFactor enum D labels ha hb hE hmin hU hk hden p hp0 (-1) =
        (Real.exp (-originalDenjoyGreen D p (-1)) : ℂ) := by
  have hL := negativeBaseGreenLog_spec enum D labels ha hb hE hmin hU hk hden p hp0
  refine ⟨hL.1.cexp, fun _ => Complex.exp_ne_zero _, fun z hz => ?_, ?_⟩
  · change ‖Complex.exp (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 z)‖ = _
    rw [Complex.norm_exp, hL.2.1 z hz]
  · change Complex.exp (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 (-1)) = _
    rw [hL.2.2, Complex.ofReal_exp]

#print axioms harmonicOnNhd_originalGreen_square
#print axioms squareGreenLog_spec
#print axioms negativeBaseGreenLog_spec
#print axioms negativeBaseGreenLog_eq_zero_of_mem
#print axioms negativeBaseGreenFactor_spec

end Cantor.InverseSpectral.InfiniteAbel
