module

public import Cantor.InverseSpectral.InfiniteAbel.FiniteMartinSeparator
public import Cantor.InverseSpectral.InfiniteAbel.MovingCarrierConvergence

/-! # Uniform actual Martin separators from genuine compact convergence

The free square-root lower bound handles the two unbounded ends of a
vertical line. Actual compact-uniform convergence handles its bounded
middle, giving a common positive lower bound for all sufficiently late
functions. A separate local consequence gives an eventual zero-boundary
modulus. No spectral-density premise for any moving finite set is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open Cantor.Operators
open scoped Topology

theorem eventually_uniform_vertical_martin_separator {F : ℕ → ℂ → ℝ} {M : ℂ → ℝ}
    (hMc : Continuous M) (hfree : ∀ z, freeMartin z ≤ M z)
    (hFfree : ∀ n z, freeMartin z ≤ F n z)
    (hconv : TendstoLocallyUniformly F M atTop) {c : ℝ} (hpos : 0 < M (c : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℂ, z.re = c → 1 ≤ C * F n z := by
  obtain ⟨m, hm, hline⟩ := exists_positive_vertical_martin_lower hMc hfree hpos
  let R : ℝ := |c|+3
  let K : Set ℂ := closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcompact : TendstoUniformlyOn F M atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      ((tendstoLocallyUniformlyOn_univ.mpr hconv).mono (subset_univ K))
  have hsmall := Metric.tendstoUniformlyOn_iff.mp hcompact (m/2) (half_pos hm)
  let d : ℝ := min 1 (m/2)
  have hd : 0 < d := lt_min (by norm_num) (half_pos hm)
  refine ⟨d⁻¹, inv_pos.mpr hd, ?_⟩
  filter_upwards [hsmall] with n hn z hz
  have hlower : d ≤ F n z := by
    by_cases hzK : z ∈ K
    · have hdist : |M z-F n z| < m/2 := by simpa only [Real.dist_eq] using hn z hzK
      have hupper := (abs_lt.mp hdist).2
      exact (min_le_right _ _).trans (by linarith [hline z hz])
    · have hnorm : R < ‖z‖ := by
        simpa only [K, mem_closedBall, dist_zero_right, not_le] using hzK
      have hfree1 := freeMartin_ge_one_of_re_eq hz (by dsimp only [R] at hnorm; linarith)
      exact (min_le_left _ _).trans (hfree1.trans (hFfree n z))
  rw [← div_eq_inv_mul]
  exact (one_le_div hd).mpr hlower

theorem eventual_zero_modulus_of_martin_convergence {F : ℕ → ℂ → ℝ} {M : ℂ → ℝ}
    (hMc : Continuous M) (hconv : TendstoLocallyUniformly F M atTop)
    {x : ℂ} (hx : M x = 0) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z| < epsilon := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hδ⟩ := Metric.continuousAt_iff.mp hMc.continuousAt
    (epsilon/2) (half_pos hepsilon)
  have hK : IsCompact (closedBall x 1) := isCompact_closedBall _ _
  have hcompact : TendstoUniformlyOn F M atTop (closedBall x 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      ((tendstoLocallyUniformlyOn_univ.mpr hconv).mono (subset_univ _))
  refine ⟨min (delta/2) 1, lt_min (half_pos hdelta) zero_lt_one, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcompact (epsilon/2) (half_pos hepsilon)] with n hn z hz
  have hzK : z ∈ closedBall x 1 := mem_closedBall.mpr (hz.trans (min_le_right _ _))
  have hdz : dist z x < delta := lt_of_le_of_lt (hz.trans (min_le_left _ _)) (by linarith)
  have hMz : |M z| < epsilon/2 := by simpa only [Real.dist_eq, hx, sub_zero] using hδ hdz
  have hFz : |F n z-M z| < epsilon/2 := by
    rw [abs_sub_comm]
    simpa only [Real.dist_eq] using hn z hzK
  calc
    |F n z| = |(F n z-M z)+M z| := by congr 1; ring
    _ ≤ |F n z-M z|+|M z| := abs_add_le _ _
    _ < epsilon := by linarith

#print axioms eventually_uniform_vertical_martin_separator
#print axioms eventual_zero_modulus_of_martin_convergence

end Cantor.InverseSpectral.InfiniteAbel
