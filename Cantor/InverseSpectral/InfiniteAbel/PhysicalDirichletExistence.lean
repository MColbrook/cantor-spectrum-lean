module

public import Cantor.InverseSpectral.InfiniteAbel.PhysicalDirichletPullback
public import Cantor.InverseSpectral.DirectCauchy.ContinuousDirichletData

/-! # Constructed physical bounded Dirichlet solution for a compact cutoff

The compactified continuous datum and the already proved actual compact
Dirichlet solver supply a genuine solution. The actual Kelvin pullback
and removability theorem yield global continuity, exact original trace,
harmonicity, range bounds and decay at physical infinity. No Dirichlet
solution or limit is supplied as a hypothesis.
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

theorem exists_actual_physical_dirichlet_cutoff {chi : ℂ → ℝ} (hchi : Continuous chi)
    {R M : ℝ} (hout : ∀ z : ℂ, R ≤ ‖z‖ → chi z = 0) (hM : 0 ≤ M)
    (hchiBound : ∀ z, chi z ∈ Icc 0 M) :
    ∃ H : ℂ → ℝ, Continuous H ∧ (∀ z, H z ∈ Icc 0 M) ∧
      HarmonicOnNhd H (realCarrier E)ᶜ ∧ EqOn H chi (realCarrier E) ∧
      Tendsto H (cobounded ℂ) (𝓝 0) := by
  let f : C(compactSpectrum E,ℝ) := physicalCompactBoundaryDatum E chi hchi hout
  have hf : ∀ x, f x ∈ Icc 0 M := fun x => compactifiedPhysicalDatum_range hM hchiBound (x.val : ℂ)
  obtain ⟨H, hHc, hHb, hHh, htrace, L, hL⟩ :=
    exists_actual_range_preserving_compact_dirichlet enum D labels ha hb hE hmin hU hk hk1 hden f hM hf
  have hH0 : H 0 = 0 := by
    have h := htrace ⟨0, Or.inl rfl⟩
    exact h.trans (compactifiedPhysicalDatum_zero chi)
  refine ⟨physicalDirichletPullback H L, continuous_physicalDirichletPullback hHc hL,
    physicalDirichletPullback_range hHb hL, harmonicOnNhd_physicalDirichletPullback hE hmin hHh hL,
    ?_, tendsto_physicalDirichletPullback_cobounded_zero hHc hH0 L⟩
  have hreal (x : ℝ) (hx : x∈E) : physicalDirichletPullback H L (x : ℂ) = chi (x : ℂ) := by
    have hxp : (x : ℂ) ≠ -1 := by
      intro heq
      have hr := congrArg Complex.re heq
      have hx0 := hmin.2 hx
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hr
      linarith
    have hxK : spectralCompactification x ∈ compactSpectrum E := Or.inr ⟨x,hx,rfl⟩
    calc
      _ = H (((x : ℂ)+1)⁻¹) := Function.update_of_ne hxp _ _
      _ = H (spectralCompactification x : ℂ) := by simp only [spectralCompactification, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
      _ = f ⟨spectralCompactification x,hxK⟩ := by convert! htrace ⟨spectralCompactification x,hxK⟩ using 1
      _ = _ := physicalCompactBoundaryDatum_trace hmin chi hchi hout hx
  intro z hz
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz.1])
  simpa only [← hzr] using hreal z.re hz.2

#print axioms exists_actual_physical_dirichlet_cutoff

end Cantor.InverseSpectral.InfiniteAbel
