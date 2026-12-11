module

public import Cantor.Operators.Perturbation
public import Cantor.Operators.ApproximateSpectrum
public import Cantor.Operators.CanonicalSpectrumBridge
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-! # Actual spectral stability under bounded potential perturbations

Self-adjoint spectral points admit arbitrarily small genuine domain
residuals, by the proved resolvent lower-bound criterion. A bounded
perturbation changes those residuals by at most its norm. The actual PVM
gap estimate then gives a genuine nearby spectral value of the perturbed
operator. No spectral-continuity oracle is assumed.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open TauCeti Cantor.Operators
open scoped BoundedContinuousFunction InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_small_relative_spectral_residual (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {E epsilon : ℝ} (hE : E∈A.realSpectrum) (hepsilon : 0 < epsilon) :
    ∃ x : A.domain, ‖A x-(E:ℂ) • (x:H)‖ < epsilon*‖(x:H)‖ := by
  by_contra hn
  push Not at hn
  have hres : (E:ℂ)∈A.resolventSet := hA.mem_resolventSet_of_norm_le hepsilon (fun x => by
    rw [norm_sub_rev]
    exact hn x)
  exact (A.mem_spectrum_iff _).mp (LinearPMap.mem_realSpectrum_iff.mp hE) hres

theorem exists_realSpectrum_bounded_perturbation_lt (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x,y⟫_ℂ=⟪x,B y⟫_ℂ)
    {E r : ℝ} (hE : E∈A.realSpectrum) (hr : ‖B‖ < r) :
    ∃ E'∈(B.toLinearMap +ᵥ A).realSpectrum, |E'-E|<r := by
  let C := B.toLinearMap +ᵥ A
  have hC : IsSelfAdjoint C := isSelfAdjoint_bounded_perturbation hA hB
  obtain ⟨x,hx⟩ := exists_small_relative_spectral_residual A hA hE (sub_pos.mpr hr)
  let y : C.domain := x
  have hres : ‖C y-(E:ℂ) • (y:H)‖ < r*‖(y:H)‖ := by
    change ‖B (x:H)+A x-(E:ℂ) • (x:H)‖ < r*‖(x:H)‖
    calc
      _ = ‖B (x:H)+(A x-(E:ℂ) • (x:H))‖ := by congr 1; abel
      _ ≤ ‖B (x:H)‖+‖A x-(E:ℂ) • (x:H)‖ := norm_add_le _ _
      _ < r*‖(x:H)‖ := by nlinarith [B.le_opNorm (x:H)]
  exact exists_realSpectrum_abs_sub_lt_of_residual_lt C hC y E r hres

theorem exists_schrodingerSpectrum_near_of_norm_sub_lt (V W : ℝ →ᵇ ℝ) {E r : ℝ}
    (hE : E∈schrodingerSpectrum V) (hr : ‖V-W‖ < r) :
    ∃ E'∈schrodingerSpectrum W, |E'-E|<r := by
  have hcanonical : E∈(schrodinger V).realSpectrum := by
    simpa only [schrodingerSpectrum,realSpectrum_eq_canonical] using hE
  have hnorm : ‖potentialOp (W-V)‖ < r :=
    (potentialOp_norm_le (W-V)).trans_lt (by rwa [norm_sub_rev])
  have h := exists_realSpectrum_bounded_perturbation_lt (schrodinger V)
    (schrodinger_isSelfAdjoint ℝ V) (potentialOp (W-V))
    (potentialOp_symmetric (W-V)) hcanonical hnorm
  rw [← schrodinger_eq_bounded_perturbation W V] at h
  simpa only [schrodingerSpectrum,realSpectrum_eq_canonical] using h

#print axioms exists_small_relative_spectral_residual
#print axioms exists_realSpectrum_bounded_perturbation_lt
#print axioms exists_schrodingerSpectrum_near_of_norm_sub_lt

end Cantor.ThinSpectrum
