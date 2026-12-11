module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenAllPoles
public import Cantor.InverseSpectral.InfiniteAbel.ComplexGreenFactor

/-! # Constructed normalized holomorphic Green logarithms for all divisor poles

Canonical simply connected harmonic conjugation constructs a logarithm
with real part -G and real normalization at i. Spectral poles have the
literal zero logarithm, so both endpoints of every divisor gap are
included. The exponential gives actual normalized factors for every
real pole, with no supplied logarithm, branch or product convergence.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_normalized_holomorphic_greenLog {G : ℂ → ℝ}
    (hG : HarmonicOnNhd G upperHalfPlaneSet) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, (L z).re = -G z) ∧ L I = (-G I : ℝ) := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  obtain ⟨F, hF, hFre⟩ := hG.neg.exists_analyticOnNhd_re_eq_of_isSimplyConnected isOpen_upperHalfPlaneSet
    (Convex.isSimplyConnected (convex_halfSpace_im_gt 0) ⟨I, hI⟩)
  let L : ℂ → ℂ := fun z => F z-((F I).im : ℂ)*I
  have hL : AnalyticOnNhd ℂ L upperHalfPlaneSet := by convert! hF.sub analyticOnNhd_const using 1
  have hLre : ∀ z ∈ upperHalfPlaneSet, (L z).re = -G z := by
    intro z hz
    simp only [L, sub_re, mul_I_re, ofReal_im, neg_zero, sub_zero]
    exact hFre hz
  refine ⟨L, hL, hLre, ?_⟩
  apply Complex.ext
  · simpa only [ofReal_re] using hLre I hI
  · simp [L]

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))

def originalGreenLog (p : ℝ) : ℂ → ℂ := by
  classical
  exact if p ∈ E then fun _ => 0 else Classical.choose (exists_normalized_holomorphic_greenLog
    (harmonicOnNhd_originalGreen_upper enum D labels ha hb hE hmin hU hk hden p))

theorem originalGreenLog_spec (p : ℝ) :
    AnalyticOnNhd ℂ (originalGreenLog enum D labels ha hb hE hmin hU hk hden p) upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, (originalGreenLog enum D labels ha hb hE hmin hU hk hden p z).re =
        -originalDenjoyGreen D p z) ∧
      originalGreenLog enum D labels ha hb hE hmin hU hk hden p I = (-originalDenjoyGreen D p I : ℝ) := by
  classical
  by_cases hp : p ∈ E
  · simp only [originalGreenLog, ite_eq_left hp]
    refine ⟨analyticOnNhd_const, fun z _ => ?_, ?_⟩ <;>
      rw [originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hp] <;> simp
  · simpa only [originalGreenLog, ite_eq_right hp] using
      Classical.choose_spec (exists_normalized_holomorphic_greenLog
        (harmonicOnNhd_originalGreen_upper enum D labels ha hb hE hmin hU hk hden p))

theorem originalGreenLog_eq_zero_of_mem {p : ℝ} (hp : p ∈ E) :
    originalGreenLog enum D labels ha hb hE hmin hU hk hden p = fun _ => 0 := by
  classical
  exact ite_eq_left hp

def originalGreenFactorAll (p : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (originalGreenLog enum D labels ha hb hE hmin hU hk hden p z)

theorem originalGreenFactorAll_spec (p : ℝ) :
    AnalyticOnNhd ℂ (originalGreenFactorAll enum D labels ha hb hE hmin hU hk hden p) upperHalfPlaneSet ∧
      (∀ z : ℂ, originalGreenFactorAll enum D labels ha hb hE hmin hU hk hden p z ≠ 0) ∧
      (∀ z ∈ upperHalfPlaneSet, ‖originalGreenFactorAll enum D labels ha hb hE hmin hU hk hden p z‖ =
        Real.exp (-originalDenjoyGreen D p z)) ∧
      originalGreenFactorAll enum D labels ha hb hE hmin hU hk hden p I =
        (Real.exp (-originalDenjoyGreen D p I) : ℂ) := by
  have hL := originalGreenLog_spec enum D labels ha hb hE hmin hU hk hden p
  refine ⟨hL.1.cexp, fun _ => Complex.exp_ne_zero _, fun z hz => ?_, ?_⟩
  · change ‖Complex.exp (originalGreenLog enum D labels ha hb hE hmin hU hk hden p z)‖ = _
    rw [Complex.norm_exp, hL.2.1 z hz]
  · change Complex.exp (originalGreenLog enum D labels ha hb hE hmin hU hk hden p I) = _
    rw [hL.2.2, Complex.ofReal_exp]

theorem originalGreenFactorAll_eq_one_of_mem {p : ℝ} (hp : p ∈ E) (z : ℂ) :
    originalGreenFactorAll enum D labels ha hb hE hmin hU hk hden p z = 1 := by
  unfold originalGreenFactorAll
  rw [originalGreenLog_eq_zero_of_mem enum D labels ha hb hE hmin hU hk hden hp]
  exact Complex.exp_zero

#print axioms exists_normalized_holomorphic_greenLog
#print axioms originalGreenLog_spec
#print axioms originalGreenLog_eq_zero_of_mem
#print axioms originalGreenFactorAll_spec
#print axioms originalGreenFactorAll_eq_one_of_mem

end Cantor.InverseSpectral.InfiniteAbel
