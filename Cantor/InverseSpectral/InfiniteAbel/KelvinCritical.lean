module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenCauchy

/-! # Actual planar critical points are preserved by Kelvin inversion

Both exact inverse coordinate identities are used with the genuine real
Frechet chain rule. Their derivatives need no assumed inverse relation:
the actual two coordinate compositions are the identity. The physical
Green pole is excluded explicitly.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem fderiv_comp_kelvin_zero_iff {f : ℂ → ℝ} {w : ℂ} (hw : w≠0)
    (hf : DifferentiableAt ℝ f (kelvinCoordinate w)) :
    fderiv ℝ (fun z=>f (kelvinCoordinate z)) w=0 ↔ fderiv ℝ f (kelvinCoordinate w)=0 := by
  let g : ℂ → ℝ := fun z=>f (kelvinCoordinate z)
  let psi : ℂ → ℂ := fun z=>(z+1)⁻¹
  have hPhi : DifferentiableAt ℝ kelvinCoordinate w :=
    ((hasDerivAt_inv hw).differentiableAt.restrictScalars ℝ).sub_const 1
  have hGdiff : DifferentiableAt ℝ g w := hf.comp w hPhi
  have hIdentity : (fun z=>g (psi z))=f := by
    funext z
    dsimp only [g,psi,kelvinCoordinate]
    rw [inv_inv,add_sub_cancel_right]
  have hPsiInv : psi (kelvinCoordinate w)=w := by simp only [psi,kelvinCoordinate,sub_add_cancel,inv_inv]
  have hneq : kelvinCoordinate w+1≠0 := by
    simpa only [kelvinCoordinate,sub_add_cancel] using inv_ne_zero hw
  have hsum : HasDerivAt (fun z : ℂ=>z+1) (1 : ℂ) (kelvinCoordinate w) :=
    (hasDerivAt_id (kelvinCoordinate w)).add_const (1 : ℂ)
  have hPsi : DifferentiableAt ℝ psi (kelvinCoordinate w) := by
    convert! (((hasDerivAt_inv hneq).comp (kelvinCoordinate w) hsum).differentiableAt.restrictScalars ℝ) using 1
  have hForward : fderiv ℝ g w=(fderiv ℝ f (kelvinCoordinate w)).comp (fderiv ℝ kelvinCoordinate w) := by
    convert! (hf.hasFDerivAt.comp w hPhi.hasFDerivAt).fderiv using 1
  have hGat : HasFDerivAt g (fderiv ℝ g w) (psi (kelvinCoordinate w)) := by
    rw [hPsiInv]
    exact hGdiff.hasFDerivAt
  have hBack : fderiv ℝ f (kelvinCoordinate w)=
      (fderiv ℝ g w).comp (fderiv ℝ psi (kelvinCoordinate w)) := by
    have h := (hGat.comp (kelvinCoordinate w) hPsi.hasFDerivAt).fderiv
    change fderiv ℝ (fun z=>g (psi z)) (kelvinCoordinate w)=_ at h
    rwa [hIdentity] at h
  constructor
  · intro hzero
    change fderiv ℝ g w=0 at hzero
    rw [hBack,hzero,ContinuousLinearMap.zero_comp]
  · intro hzero
    change fderiv ℝ g w=0
    rw [hForward,hzero,ContinuousLinearMap.zero_comp]

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem physicalGreen_critical_iff_compact {q : ℂ} (hq : q∈(realCarrier E)ᶜ) (hqP : q≠-1) :
    fderiv ℝ (originalDenjoyGreen D (-1)) q=0 ↔
      fderiv ℝ (originalKelvinGreen D) ((q+1)⁻¹)=0 := by
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hpΩ : ((-1 : ℝ) : ℂ)∈(realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  have hqP' : q≠((-1 : ℝ) : ℂ) := by simpa only [ofReal_neg,ofReal_one] using hqP
  have hGdiff := (harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0 hpΩ q ⟨hq,hqP'⟩).1.differentiableAt two_ne_zero
  have hsum : q+1≠0 := by intro heq;apply hqP;linear_combination heq
  have hw : (q+1)⁻¹≠0 := inv_ne_zero hsum
  have hCoord : kelvinCoordinate ((q+1)⁻¹)=q := by simp only [kelvinCoordinate,inv_inv,add_sub_cancel_right]
  have hDiff : DifferentiableAt ℝ (originalDenjoyGreen D (-1)) (kelvinCoordinate ((q+1)⁻¹)) := by
    rw [hCoord]
    exact hGdiff
  have h := (fderiv_comp_kelvin_zero_iff hw hDiff).symm
  rw [hCoord] at h
  exact h

#print axioms fderiv_comp_kelvin_zero_iff
#print axioms physicalGreen_critical_iff_compact

end Cantor.InverseSpectral.InfiniteAbel
