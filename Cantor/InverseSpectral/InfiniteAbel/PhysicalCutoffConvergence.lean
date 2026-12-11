module

public import Cantor.InverseSpectral.InfiniteAbel.PhysicalCutoffExtensions
public import Cantor.InverseSpectral.InfiniteAbel.PhysicalDirichletExistence

/-! # Genuine convergence of bounded-radius cutoff extensions

The actual limiting bounded Dirichlet solution has the prescribed trace
and tends to zero at physical infinity. On the outer circle the actual
finite extension is zero and the limiting solution is small. On the
carrier the two agree exactly. Two ordinary bounded maximum principles
give a uniform error throughout the finite domain, hence actual pointwise
convergence at every original resolvent point. No convergence is supplied.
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
  (chi : ℂ → ℝ) (hchi : ContDiff ℝ ∞ chi)

theorem eventually_physicalCutoffExtension_close {R : ℝ}
    (hout : ∀ z : ℂ, R ≤ ‖z‖ → chi z = 0)
    {H : ℂ → ℝ} (hc : Continuous H) (hh : HarmonicOnNhd H (realCarrier E)ᶜ)
    (htrace : EqOn H chi (realCarrier E)) (ht : Tendsto H (cobounded ℂ) (𝓝 0))
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ n in atTop, ∀ p ∈ physicalCutoffDomain E hE n,
      |physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n p-H p| ≤ epsilon := by
  have hsmall : ∀ᶠ z : ℂ in cobounded ℂ, |H z|<epsilon := by
    have h := ht.eventually (ball_mem_nhds (0 : ℝ) he)
    simpa only [mem_ball, Real.dist_eq, sub_zero] using h
  obtain ⟨B, _, hB⟩ := hasBasis_cobounded_norm.eventually_iff.mp hsmall
  filter_upwards [tendsto_physicalCutoffRadius.eventually_ge_atTop (max R B)] with n hn
  let F : ℂ → ℝ := physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n
  have hs := physicalCutoffExtension_spec enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n
  have hH : HarmonicOnNhd H (physicalCutoffDomain E hE n) := hh.mono (fun _ hz => hz.2)
  have hHC : ContinuousOn H (closure (physicalCutoffDomain E hE n : Set ℂ)) := hc.continuousOn
  have hfront : ∀ z ∈ frontier (physicalCutoffDomain E hE n : Set ℂ), |F z-H z|≤epsilon := by
    intro z hz
    have hFz : F z=chi z := hs.2.2.1 hz
    rcases frontier_physicalCutoffDomain hE n hz with hzE | hnorm
    · rw [hFz, htrace hzE, sub_self, abs_zero]
      exact he.le
    · have hchi0 : chi z=0 := hout z (by rw [hnorm]; exact (le_max_left R B).trans hn)
      have hHz := hB ((le_max_right R B).trans (hn.trans (le_of_eq hnorm.symm)))
      rw [hFz, hchi0, zero_sub, abs_neg]
      exact hHz.le
  intro p hp
  have hup : F p ≤ H p+epsilon :=
    hs.1.subharmonicOn.le_of_le_frontier (physicalCutoffDomain E hE n).isOpen
      (isBounded_ball.subset sdiff_subset) hs.2.1 (hH.add (harmonicOnNhd_const epsilon))
      (hHC.add continuousOn_const) (fun z hz => by have h := (abs_le.mp (hfront z hz)).2; change F z≤H z+epsilon; linarith)
      p (subset_closure hp)
  have hlo : H p ≤ F p+epsilon :=
    hH.subharmonicOn.le_of_le_frontier (physicalCutoffDomain E hE n).isOpen
      (isBounded_ball.subset sdiff_subset) hHC (hs.1.add (harmonicOnNhd_const epsilon))
      (hs.2.1.add continuousOn_const) (fun z hz => by have h := (abs_le.mp (hfront z hz)).1; change H z≤F z+epsilon; linarith)
      p (subset_closure hp)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tendsto_physicalCutoffExtension {R : ℝ}
    (hout : ∀ z : ℂ, R ≤ ‖z‖ → chi z = 0)
    {H : ℂ → ℝ} (hc : Continuous H) (hh : HarmonicOnNhd H (realCarrier E)ᶜ)
    (htrace : EqOn H chi (realCarrier E)) (ht : Tendsto H (cobounded ℂ) (𝓝 0))
    {p : ℂ} (hp : p ∈ (realCarrier E)ᶜ) :
    Tendsto (fun n => physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n p)
      atTop (𝓝 (H p)) := by
  rw [Metric.tendsto_nhds]
  intro epsilon he
  have he2 : 0<epsilon/2 := half_pos he
  have hclose := eventually_physicalCutoffExtension_close enum D labels ha hb hE hmin hU hk hk1 hden
    chi hchi hout hc hh htrace ht he2
  filter_upwards [hclose, tendsto_physicalCutoffRadius.eventually_gt_atTop ‖p‖] with n hn hpR
  have hpΩ : p ∈ physicalCutoffDomain E hE n := ⟨by simpa only [mem_ball, dist_zero_right] using hpR, hp⟩
  have hbnd := hn p hpΩ
  rw [Real.dist_eq]
  exact hbnd.trans_lt (half_lt_self he)

#print axioms eventually_physicalCutoffExtension_close
#print axioms tendsto_physicalCutoffExtension

end Cantor.InverseSpectral.InfiniteAbel
