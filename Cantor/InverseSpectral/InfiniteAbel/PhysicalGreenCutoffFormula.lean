module

public import Cantor.InverseSpectral.InfiniteAbel.PhysicalGreenIntegral
public import Cantor.InverseSpectral.InfiniteAbel.PhysicalCutoffConvergence

/-! # Genuine Green cutoff representation on the original infinite-gap domain

The actual finite-radius source formulas pass to their independently
proved Dirichlet and Green-integral limits. The conclusion uses the
literal original Green kernel and the actual constructed bounded
physical Dirichlet solution. No representation or convergence identity
is assumed. Flux, monodromy and character identification remain separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ContDiff Laplacian

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
  (chi : ℂ → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchis : HasCompactSupport chi)
  {R : ℝ} (hout : ∀ z : ℂ, R ≤ ‖z‖ → chi z = 0)

include ha hb hE hmin hU hk hk1 hden hchi hchis hout

theorem physical_harmonic_cutoff_green_formula
    {H : ℂ → ℝ} (hc : Continuous H) (hh : HarmonicOnNhd H (realCarrier E)ᶜ)
    (htrace : EqOn H chi (realCarrier E)) (ht : Tendsto H (cobounded ℂ) (𝓝 0))
    {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (hnearp : ∀ᶠ z in 𝓝 (p : ℂ), Δ chi z = 0) :
    H (p : ℂ) = chi (p : ℂ)+(1/(2*Real.pi))*(∫ z, originalDenjoyGreen D p z*Δ chi z) := by
  have hFp : (p : ℂ) ∉ tsupport (Δ chi) := notMem_tsupport_iff_eventuallyEq.mpr hnearp
  have hI := tendsto_physicalGreen_integral enum D labels ha hb hE hmin hU hk hk1 hden hp
    ((hchi.of_le (by simp)).continuous_laplacian) hchis.laplacian hFp
  have hH := tendsto_physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi hout hc hh htrace ht hp
  have hRhs := (hI.const_mul (1/(2*Real.pi))).const_add (chi (p : ℂ))
  have heq : (fun n => physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n (p : ℂ)) =ᶠ[atTop]
      (fun n => chi (p : ℂ)+(1/(2*Real.pi))*(∫ z in physicalCutoffDomain E hE n,
        perronGreen (physicalCutoffDomain E hE n) (p : ℂ) z*Δ chi z)) := by
    filter_upwards [tendsto_physicalCutoffRadius.eventually_gt_atTop ‖(p : ℂ)‖] with n hn
    have hpN : (p : ℂ) ∈ physicalCutoffDomain E hE n := ⟨by simpa only [mem_ball,dist_zero_right] using hn,hp⟩
    exact (physicalCutoffExtension_spec enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n).2.2.2 _ hpN hnearp
  exact tendsto_nhds_unique hH (hRhs.congr' heq.symm)

theorem exists_actual_physical_dirichlet_green_formula {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, chi z ∈ Icc 0 M) :
    ∃ H : ℂ → ℝ, Continuous H ∧ (∀ z, H z ∈ Icc 0 M) ∧
      HarmonicOnNhd H (realCarrier E)ᶜ ∧ EqOn H chi (realCarrier E) ∧
      Tendsto H (cobounded ℂ) (𝓝 0) ∧
      ∀ p : ℝ, (p : ℂ) ∈ (realCarrier E)ᶜ → (∀ᶠ z in 𝓝 (p : ℂ), Δ chi z = 0) →
        H (p : ℂ) = chi (p : ℂ)+(1/(2*Real.pi))*(∫ z, originalDenjoyGreen D p z*Δ chi z) := by
  obtain ⟨H,hc,hbnd,hh,htrace,ht⟩ := exists_actual_physical_dirichlet_cutoff enum D labels ha hb hE hmin hU hk hk1 hden
    hchi.continuous hout hM hbound
  exact ⟨H,hc,hbnd,hh,htrace,ht,fun p hp hnear =>
    physical_harmonic_cutoff_green_formula enum D labels ha hb hE hmin hU hk hk1 hden chi hchi hchis hout
      hc hh htrace ht hp hnear⟩

#print axioms physical_harmonic_cutoff_green_formula
#print axioms exists_actual_physical_dirichlet_green_formula

end Cantor.InverseSpectral.InfiniteAbel
