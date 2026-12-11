module

public import Cantor.InverseSpectral.InfiniteAbel.CompactDirichletExhaustion
public import Cantor.InverseSpectral.InfiniteAbel.ContinuousBoundaryModulus

/-! # The actual bounded harmonic limit attains all continuous carrier values

The compact carrier's actual quantitative density and the proved
positive-part modulus apply uniformly to every genuine Dirichlet stage.
Pointwise convergence passes this common modulus to the actual limit.
The limit is consequently continuous on the whole plane and equals the
given continuous datum on the literal compact carrier.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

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

theorem compactDirichletStage_uniform_boundary_modulus {c : ℝ} (hc : c ∈ compactSpectrum E)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ n : ℕ, ∀ z : ℂ, ‖z-(c : ℂ)‖ ≤ delta →
      |compactDirichletStage E g n z-g (c : ℂ)| < epsilon := by
  have hK : IsClosed (compactSpectrum E) := isClosed_compactSpectrum hE hmin
  have hη : 0 < kappa^2/100 := by positivity
  have hη1 : kappa^2/100 ≤ 1 := by nlinarith
  have hdenK : ∀ r : ℝ, 0 < r → r ≤ (1/2 : ℝ) →
      ENNReal.ofReal ((kappa^2/100)*r) ≤ volume (compactSpectrum E ∩ Ioo (c-r) (c+r)) :=
    fun r hr hrR => compactSpectrum_density hE hmin hk hk1 hden hc hr (hrR.trans (by norm_num))
  have hFc (n : ℕ) := compactDirichletStage_continuous enum D labels ha hb hE hmin hU hk hk1 hden hg hgout n
  have hFH (n : ℕ) : HarmonicOnNhd (compactDirichletStage E g n)
      (ball (c : ℂ) (1/2 : ℝ) \ realCarrier (compactSpectrum E)) := by
    apply (compactDirichletStage_harmonic enum D labels ha hb hE hmin hU hk hk1 hden hg n).mono
    intro z hz
    refine ⟨?_, hz.2⟩
    rw [mem_ball, dist_zero_right]
    have hdist : ‖z-(c : ℂ)‖ < (1/2 : ℝ) := mem_ball_iff_norm.mp hz.1
    have hcnorm : ‖(c : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (compactSpectrum_subset_unit_interval hmin hc).1]
      exact (compactSpectrum_subset_unit_interval hmin hc).2
    have hnorm := norm_le_norm_sub_add z (c : ℂ)
    dsimp only [compactDirichletRadius]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hFM (n : ℕ) (z : ℂ) : |compactDirichletStage E g n z| ≤ M := by
    have hbnd := compactDirichletStage_bounds hE hmin hg0 hgM n z
    rw [abs_of_nonneg hbnd.1]
    exact hbnd.2
  exact uniform_continuous_trace_modulus hK (by norm_num : (0 : ℝ) < 1/2) hη hη1 hdenK hFc hFH hFM hg
    (fun n z hz => compactDirichletStage_carrier_value enum D labels ha hb hE hmin hU hk hk1 hden hg n hz) hepsilon

omit hgout hg0 hgM in
theorem compactDirichletLimit_carrier_value {z : ℂ} (hz : z ∈ realCarrier (compactSpectrum E)) :
    compactDirichletLimit E g z = g z := by
  have heq : ∀ n, compactDirichletStage E g n z = g z :=
    fun n => compactDirichletStage_carrier_value enum D labels ha hb hE hmin hU hk hk1 hden hg n hz
  simp only [compactDirichletLimit, heq, ciSup_const]

theorem continuous_compactDirichletLimit : Continuous (compactDirichletLimit E g) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  by_cases hξ : ξ ∈ realCarrier (compactSpectrum E)
  · rw [Metric.continuousAt_iff]
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hmod⟩ := compactDirichletStage_uniform_boundary_modulus enum D labels ha hb
      hE hmin hU hk hk1 hden hg hgout hg0 hgM hξ.2 (half_pos hepsilon)
    have hξreal : ξ = (ξ.re : ℂ) := Complex.ext (by simp) (by simp [hξ.1])
    refine ⟨delta, hdelta, fun z hz => ?_⟩
    have hzδ : ‖z-(ξ.re : ℂ)‖ ≤ delta := by
      simpa only [← hξreal, dist_eq_norm] using hz.le
    have hlim := ((tendsto_compactDirichletStage enum D labels ha hb hE hmin hU hk hk1 hden
      hg hgout hg0 hgM z).sub_const (g (ξ.re : ℂ))).abs
    have hle : |compactDirichletLimit E g z-g (ξ.re : ℂ)| ≤ epsilon/2 :=
      le_of_tendsto hlim (Eventually.of_forall (fun n => (hmod n z hzδ).le))
    rw [Real.dist_eq, compactDirichletLimit_carrier_value enum D labels ha hb hE hmin hU hk hk1 hden hg hξ,
      congrArg g hξreal]
    exact hle.trans_lt (half_lt_self hepsilon)
  · exact (harmonicOnNhd_compactDirichletLimit enum D labels ha hb hE hmin hU hk hk1 hden
      hg hgout hg0 hgM ξ hξ).1.continuousAt

#print axioms compactDirichletStage_uniform_boundary_modulus
#print axioms compactDirichletLimit_carrier_value
#print axioms continuous_compactDirichletLimit

end Cantor.InverseSpectral.InfiniteAbel
