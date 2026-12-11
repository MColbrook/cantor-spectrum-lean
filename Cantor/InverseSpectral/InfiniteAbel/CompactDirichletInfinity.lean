module

public import Cantor.InverseSpectral.InfiniteAbel.CompactDirichletBoundary
public import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity

/-! # An actual value at infinity for the constructed bounded Dirichlet solution

Inversion pulls a bounded exterior harmonic function to a genuinely
bounded punctured harmonic function. Canonical harmonic removability
constructs its value at zero and the actual planar limit at infinity.
The resulting Dirichlet existence theorem supplies continuous global
boundary attainment, actual harmonicity, bounds and the true limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem exists_cobounded_limit_of_bounded_harmonic_exterior {H : ℂ → ℝ} {M : ℝ}
    (hH : HarmonicOnNhd H (closedBall (0 : ℂ) 1)ᶜ) (hbound : ∀ z, |H z| ≤ M) :
    ∃ L : ℝ, Tendsto H (cobounded ℂ) (𝓝 L) := by
  let V : ℂ → ℝ := fun w => H (w⁻¹)
  have hlocal : ∀ᶠ w in 𝓝[≠] (0 : ℂ), HarmonicAt V w := by
    have hball : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
    have hn0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hn1 : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    have hinv : 1 < ‖w⁻¹‖ := by
      rw [norm_inv, inv_eq_one_div, lt_div_iff₀ hn0, one_mul]
      exact hn1
    have hwout : w⁻¹ ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      intro hwin
      have hni : ‖w⁻¹‖ ≤ 1 := by simpa only [dist_zero_right] using mem_closedBall.mp hwin
      exact hinv.not_ge hni
    exact harmonicAt_comp_analyticAt (u := H) (f := fun z : ℂ => z⁻¹)
      (hH _ hwout) (analyticAt_id.inv hw0)
  have hbounded : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun w => |V w|) := by
    refine ⟨M, ?_⟩
    change ∀ᶠ w in 𝓝[≠] (0 : ℂ), |V w| ≤ M
    exact Eventually.of_forall (fun w => hbound (w⁻¹))
  have hlim := tendsto_limUnder_of_harmonicAt_of_isBoundedUnder (by simp) hlocal hbounded
  refine ⟨limUnder (𝓝[≠] (0 : ℂ)) V, ?_⟩
  have ht := hlim.comp (tendsto_inv₀_cobounded' (α := ℂ))
  convert! ht using 1
  funext z
  simp only [V, Function.comp_apply, inv_inv]

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
  {g : ℂ → ℝ} (hg : Continuous g) (hgout : ∀ z : ℂ, 2 ≤ ‖z‖ → g z = 0)
  {M : ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgM : ∀ z, g z ≤ M)

include ha hb hE hmin hU hk hk1 hden hg hgout hg0 hgM

theorem exists_compactDirichletLimit_at_infinity :
    ∃ L : ℝ, Tendsto (compactDirichletLimit E g) (cobounded ℂ) (𝓝 L) := by
  have hbound : ∀ z, |compactDirichletLimit E g z| ≤ M := by
    intro z
    have h := compactDirichletLimit_bounds hE hmin hg0 hgM z
    rw [abs_of_nonneg h.1]
    exact h.2
  have hsub : (closedBall (0 : ℂ) 1)ᶜ ⊆ (realCarrier (compactSpectrum E))ᶜ := by
    intro z hz hK
    apply hz
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hK.1])
    rw [mem_closedBall, dist_zero_right, hzr, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (compactSpectrum_subset_unit_interval hmin hK.2).1]
    exact (compactSpectrum_subset_unit_interval hmin hK.2).2
  exact exists_cobounded_limit_of_bounded_harmonic_exterior
    ((harmonicOnNhd_compactDirichletLimit enum D labels ha hb hE hmin hU hk hk1 hden hg hgout hg0 hgM).mono hsub) hbound

theorem exists_actual_bounded_compactDirichlet_extension :
    ∃ H : ℂ → ℝ, Continuous H ∧ (∀ z, 0 ≤ H z ∧ H z ≤ M) ∧
      HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      EqOn H g (realCarrier (compactSpectrum E)) ∧ ∃ L : ℝ, Tendsto H (cobounded ℂ) (𝓝 L) := by
  exact ⟨compactDirichletLimit E g,
    continuous_compactDirichletLimit enum D labels ha hb hE hmin hU hk hk1 hden hg hgout hg0 hgM,
    compactDirichletLimit_bounds hE hmin hg0 hgM,
    harmonicOnNhd_compactDirichletLimit enum D labels ha hb hE hmin hU hk hk1 hden hg hgout hg0 hgM,
    fun _ hz => compactDirichletLimit_carrier_value enum D labels ha hb hE hmin hU hk hk1 hden hg hz,
    exists_compactDirichletLimit_at_infinity enum D labels ha hb hE hmin hU hk hk1 hden hg hgout hg0 hgM⟩

#print axioms exists_cobounded_limit_of_bounded_harmonic_exterior
#print axioms exists_compactDirichletLimit_at_infinity
#print axioms exists_actual_bounded_compactDirichlet_extension

end Cantor.InverseSpectral.InfiniteAbel
