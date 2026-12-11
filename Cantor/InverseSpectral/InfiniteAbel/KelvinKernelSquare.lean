module

public import Cantor.InverseSpectral.InfiniteAbel.CompactBoundaryTrace
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicComposition

/-! # Actual reciprocal squared kernels and their full carrier traces

The reciprocal pullback is genuinely subharmonic on the compact Denjoy
domain. Its local analytic-square construction includes possible zeros
inside physical gaps. Away from the compactification point its full
carrier limit is the continuous compact rational weight.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal BigOperators Classical

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def sourceCompactSquare (n : ℕ) (theta : Divisors ℕ) (w : ℂ) : ℝ :=
  d.sourceFiniteSquare hE hmin hU n theta (kelvinCoordinate w)

theorem subharmonicOn_sourceCompactSquare (n : ℕ) (theta : Divisors ℕ) :
    SubharmonicOn (d.sourceCompactSquare hE hmin hU n theta) (realCarrier (compactSpectrum E))ᶜ := by
  have ho : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  have hw0 {w : ℂ} (hw : w∈(realCarrier (compactSpectrum E))ᶜ) : w≠0 := by
    intro h
    apply hw
    rw [h]
    exact ⟨by simp,Or.inl rfl⟩
  have hT : AnalyticOnNhd ℂ kelvinCoordinate (realCarrier (compactSpectrum E))ᶜ := by
    intro w hw
    exact ((analyticAt_id.inv (hw0 hw)).sub analyticAt_const)
  have hTE {w : ℂ} (hw : w∈(realCarrier (compactSpectrum E))ᶜ) : kelvinCoordinate w∈(realCarrier E)ᶜ := by
    intro h
    exact hw ((mem_compactCarrier_iff_kelvinCoordinate (hw0 hw)).mpr h)
  let c := d.greenReference hE hmin hU
  let x := fun j=>gapNode (d.enumeration j).left (d.enumeration j).right (theta j)
  let positive := fun j=>decide (0≤(theta j).sin)
  have hc (j : ℕ) : (c j : ℂ)∈(realCarrier E)ᶜ :=
    fun h=>(d.enumeration j).not_mem (d.greenReference_in_gap hE hmin hU j) h.2
  have hc0 (j : ℕ) : 0≤c j :=
    (hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le
  have hx0 (j : ℕ) : 0≤x j :=
    (hmin.2 (d.enumeration j).left_mem).trans (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)).1
  have hP (j : ℕ) : AnalyticOnNhd ℂ
      (fun w=>kernelFactorPolynomial E (x j) (positive j) (kelvinCoordinate w)) (realCarrier (compactSpectrum E))ᶜ := by
    intro w hw
    exact (analyticOnNhd_kernelFactorPolynomial (E := E) (x := x j) (positive j)
      (kelvinCoordinate w) (mem_univ _)).comp (hT w hw)
  have hW (j : ℕ) : HarmonicOnNhd
      (fun w=>kernelFactorWeight E d.original (c j) (x j) (positive j) (kelvinCoordinate w))
      (realCarrier (compactSpectrum E))ᶜ := by
    intro w hw
    exact harmonicAt_comp_analyticAt
      (harmonicOnNhd_kernelFactorWeight (x := x j) d.enumeration d.original d.labels d.original_left d.original_right
        hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density (hc j) (positive j)
        (kelvinCoordinate w) (hTE hw)) (hT w hw)
  have hPoly := (Finset.range n).analyticOnNhd_fun_prod (fun j _=>hP j)
  have hSum (m : ℕ) : HarmonicOnNhd
      (fun w=>∑j∈Finset.range m,kernelFactorWeight E d.original (c j) (x j) (positive j) (kelvinCoordinate w))
      (realCarrier (compactSpectrum E))ᶜ := by
    induction m with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty] using (harmonicOnNhd_const (0 : ℝ))
    | succ m ih =>
      convert! ih.add (hW m) using 1
      funext w
      simp only [Finset.sum_range_succ,Pi.add_apply]
  have hSub := subharmonicOn_norm_square_harmonic_weight ho (hSum n) hPoly
  apply hSub.congr ho
  intro w hw
  change (∏j∈Finset.range n,kernelFactorSquare E d.original (c j) (x j) (positive j) (kelvinCoordinate w))=_
  calc
    _=∏j∈Finset.range n,‖kernelFactorPolynomial E (x j) (positive j) (kelvinCoordinate w)‖^2*
      Real.exp (kernelFactorWeight E d.original (c j) (x j) (positive j) (kelvinCoordinate w)) :=
        Finset.prod_congr rfl (fun j _=>kernelFactorSquare_eq_harmonic_weight
          (D := d.original) (positive j) (hc0 j) (hx0 j) (hTE hw))
    _=_ := by
      dsimp only []
      rw [Finset.prod_mul_distrib,norm_prod,Finset.prod_pow,Real.exp_sum]

theorem exists_bound_sourceCompactSquare (n : ℕ) (theta : Divisors ℕ) :
    ∃B : ℝ,0≤B ∧ ∀w,d.sourceCompactSquare hE hmin hU n theta w≤B := by
  obtain ⟨B,hB,h⟩ := d.exists_bound_sourceFiniteSquare hE hmin hU n theta
  exact ⟨B,hB,fun w=>h (kelvinCoordinate w)⟩

theorem sourceCompactSquare_full_carrier_trace (n : ℕ) (theta : Divisors ℕ)
    (t : ℝ) (ht : t∈compactSpectrum E) (ht0 : t≠0) :
    Tendsto (d.sourceCompactSquare hE hmin hU n theta)
      (𝓝[(realCarrier (compactSpectrum E))ᶜ] (t : ℂ))
      (𝓝 (d.compactBoundaryWeight hE hmin hU n theta ⟨t,ht⟩)) := by
  rcases ht with hzero | ⟨s,hs,rfl⟩
  · exact False.elim (ht0 hzero)
  have hTc : ContinuousAt kelvinCoordinate (spectralCompactification s : ℂ) :=
    (continuousAt_id.inv₀ (show (spectralCompactification s : ℂ)≠0 by
      exact_mod_cast ne_of_gt (spectralCompactification_pos (hmin.2 hs)))).sub continuousAt_const
  have hT := hTc.tendsto.mono_left
      (show 𝓝[(realCarrier (compactSpectrum E))ᶜ] (spectralCompactification s : ℂ)≤
        𝓝 (spectralCompactification s : ℂ) from nhdsWithin_le_nhds)
  have htend := (d.continuous_sourceFiniteSquare hE hmin hU n theta).continuousAt.tendsto.comp hT
  change Tendsto (fun w=>d.sourceFiniteSquare hE hmin hU n theta (kelvinCoordinate w)) _ _
  simpa only [Function.comp_def,kelvinCoordinate_compactification,
    d.sourceFiniteSquare_on_compact_boundary hE hmin hU n theta hs] using htend

#print axioms subharmonicOn_sourceCompactSquare
#print axioms exists_bound_sourceCompactSquare
#print axioms sourceCompactSquare_full_carrier_trace

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
