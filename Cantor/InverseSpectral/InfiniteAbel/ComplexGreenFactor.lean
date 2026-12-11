module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenReciprocity
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
public import TauCeti.Analysis.Convex.SimplyConnected
public import Mathlib.Analysis.Complex.Convex

/-! # Constructed actual complex Green factors on the upper half-plane

Canonical simply connected harmonic conjugation constructs a holomorphic
function with real part minus the genuine Green kernel. Its actual
exponential has norm exp(-G), is nonzero and bounded by one, and has
positive real value at i. No holomorphic factor, harmonic conjugate or
character is supplied as a premise. Continuation across real gaps and
the divisor Hardy/evaluation identity remain separate obligations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_normalized_complexGreenFactor {G : ℂ → ℝ}
    (hG : HarmonicOnNhd G upperHalfPlaneSet) (hG0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ G z) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, B z ≠ 0) ∧
      (∀ z ∈ upperHalfPlaneSet, ‖B z‖ = Real.exp (-G z)) ∧
      (∀ z ∈ upperHalfPlaneSet, ‖B z‖ ≤ 1) ∧ B I = (Real.exp (-G I) : ℂ) := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  obtain ⟨F, hF, hFre⟩ := hG.neg.exists_analyticOnNhd_re_eq_of_isSimplyConnected isOpen_upperHalfPlaneSet
    (Convex.isSimplyConnected (convex_halfSpace_im_gt 0) ⟨I, hI⟩)
  let H : ℂ → ℂ := fun z => F z - ((F I).im : ℂ)*I
  have hH : AnalyticOnNhd ℂ H upperHalfPlaneSet := by
    convert! hF.sub analyticOnNhd_const using 1
  have hHre : ∀ z ∈ upperHalfPlaneSet, (H z).re = -G z := by
    intro z hz
    simp only [H, sub_re, mul_I_re, ofReal_im, neg_zero, sub_zero]
    exact hFre hz
  have hHI : H I = (-G I : ℝ) := by
    apply Complex.ext
    · simpa only [ofReal_re] using hHre I hI
    · simp [H]
  refine ⟨fun z => Complex.exp (H z), hH.cexp, fun z _ => Complex.exp_ne_zero _, ?_, ?_, ?_⟩
  · intro z hz
    rw [Complex.norm_exp, hHre z hz]
  · intro z hz
    rw [Complex.norm_exp, hHre z hz]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hG0 z hz))
  · change Complex.exp (H I) = (Real.exp (-G I) : ℂ)
    rw [hHI, Complex.ofReal_exp]

theorem exists_original_complexGreenFactor {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))
    {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, B z ≠ 0) ∧
      (∀ z ∈ upperHalfPlaneSet, ‖B z‖ = Real.exp (-originalDenjoyGreen D p z)) ∧
      (∀ z ∈ upperHalfPlaneSet, ‖B z‖ ≤ 1) ∧
      B I = (Real.exp (-originalDenjoyGreen D p I) : ℂ) := by
  apply exists_normalized_complexGreenFactor
    ((harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden hp).mono ?_)
    (fun z _ => originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden p z)
  intro z hz
  refine ⟨fun h => (ne_of_gt hz) h.1, ?_⟩
  intro hzp
  have him := congrArg Complex.im hzp
  simp only [ofReal_im] at him
  exact (ne_of_gt hz) him

#print axioms exists_normalized_complexGreenFactor
#print axioms exists_original_complexGreenFactor

end Cantor.InverseSpectral.InfiniteAbel
