module

public import Cantor.InverseSpectral.InfiniteAbel.BoundedKernelFactor

/-! # Actual bounded subharmonic finite source kernel moduli

Finite products retain continuity, nonnegativity and the genuine global
bounds of the regularized factors. Their product is exactly the squared
norm of a holomorphic polynomial times an exponential harmonic weight.
The checked local analytic-square construction therefore proves true
subharmonicity, including every finite divisor zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

def finiteKernelSquare (E : Set ℝ) (D : ∀n,FiniteGapData n) (c x : ℕ→ℝ)
    (positive : ℕ→Bool) (n : ℕ) (z : ℂ) : ℝ :=
  ∏j∈Finset.range n,kernelFactorSquare E D (c j) (x j) (positive j) z

theorem finiteKernelSquare_nonneg {E : Set ℝ} (D : ∀n,FiniteGapData n) (c x : ℕ→ℝ)
    (positive : ℕ→Bool) (hc0 : ∀j,0≤c j) (hx0 : ∀j,0≤x j) (n : ℕ) (z : ℂ) :
    0≤finiteKernelSquare E D c x positive n z := by
  apply Finset.prod_nonneg
  intro j hj
  exact kernelFactorSquare_nonneg (D := D) (positive j) (hc0 j) (hx0 j) z

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n)
  (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀t∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (t-r) (t+r)))
  (c x : ℕ→ℝ) (positive : ℕ→Bool) (hc : ∀j,(c j : ℂ)∈(realCarrier E)ᶜ)

include ha hb hE hmin hU hk hk1 hden hc

theorem continuous_finiteKernelSquare (n : ℕ) : Continuous (finiteKernelSquare E D c x positive n) := by
  induction n with
  | zero => change Continuous (fun z=>∏j∈Finset.range 0,kernelFactorSquare E D (c j) (x j) (positive j) z);simpa using continuous_const
  | succ n ih =>
    have hF := continuous_kernelFactorSquare (x := x n) enum D labels ha hb hE hmin hU hk hk1 hden (hc n) (positive n)
    convert! ih.mul hF using 1
    funext z
    simp only [finiteKernelSquare,Finset.prod_range_succ,Pi.mul_apply]

theorem exists_bound_finiteKernelSquare (hc0 : ∀j,0≤c j) (hx0 : ∀j,0≤x j) (n : ℕ) :
    ∃B : ℝ,0≤B ∧ ∀z,finiteKernelSquare E D c x positive n z≤B := by
  induction n with
  | zero => exact ⟨1,by norm_num,by simp [finiteKernelSquare]⟩
  | succ n ih =>
    obtain ⟨B,hB,hProdBound⟩ := ih
    obtain ⟨C,hC,hcB⟩ := exists_bound_kernelFactorSquare enum D labels ha hb hE hmin hU hk hk1 hden
      (hc n) (positive n) (hc0 n) (hx0 n)
    refine ⟨B*C,mul_nonneg hB hC,fun z=>?_⟩
    rw [finiteKernelSquare,Finset.prod_range_succ]
    exact mul_le_mul (hProdBound z) (hcB z)
      (kernelFactorSquare_nonneg (D := D) (positive n) (hc0 n) (hx0 n) z) hB

theorem subharmonicOn_finiteKernelSquare (hc0 : ∀j,0≤c j) (hx0 : ∀j,0≤x j) (n : ℕ) :
    SubharmonicOn (finiteKernelSquare E D c x positive n) (realCarrier E)ᶜ := by
  have ho : IsOpen (realCarrier E)ᶜ := (isClosed_realCarrier hE).isOpen_compl
  have hP (j : ℕ) : AnalyticOnNhd ℂ (kernelFactorPolynomial E (x j) (positive j)) (realCarrier E)ᶜ :=
    (analyticOnNhd_kernelFactorPolynomial (E := E) (x := x j) (positive j)).mono (subset_univ _)
  have hW (j : ℕ) := harmonicOnNhd_kernelFactorWeight (x := x j) enum D labels ha hb hE hmin hU hk hk1 hden
    (hc j) (positive j)
  have hPoly := (Finset.range n).analyticOnNhd_fun_prod (fun j _=>hP j)
  have hSum (m : ℕ) : HarmonicOnNhd
      (fun z=>∑j∈Finset.range m,kernelFactorWeight E D (c j) (x j) (positive j) z) (realCarrier E)ᶜ := by
    induction m with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty] using (harmonicOnNhd_const (0 : ℝ))
    | succ m ih =>
      convert! ih.add (hW m) using 1
      funext z
      simp only [Finset.sum_range_succ,Pi.add_apply]
  have hSub := subharmonicOn_norm_square_harmonic_weight ho (hSum n) hPoly
  apply hSub.congr ho
  intro z hz
  change (∏j∈Finset.range n,kernelFactorSquare E D (c j) (x j) (positive j) z)=_
  calc
    _=∏j∈Finset.range n,‖kernelFactorPolynomial E (x j) (positive j) z‖^2*
        Real.exp (kernelFactorWeight E D (c j) (x j) (positive j) z) :=
      Finset.prod_congr rfl (fun j _=>kernelFactorSquare_eq_harmonic_weight (D := D) (positive j) (hc0 j) (hx0 j) hz)
    _=_ := by
      dsimp only []
      rw [Finset.prod_mul_distrib,norm_prod,Finset.prod_pow,Real.exp_sum]

#print axioms finiteKernelSquare_nonneg
#print axioms continuous_finiteKernelSquare
#print axioms exists_bound_finiteKernelSquare
#print axioms subharmonicOn_finiteKernelSquare

end Cantor.InverseSpectral.InfiniteAbel
