module

public import Cantor.InverseSpectral.InfiniteAbel.AbelCoordinateSeries
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Genuine uniform convergence of the two-sheet real Abel series

Uniform convergence of each harmonic function on a closed gap controls
the corresponding entire divisor-circle term in the BCF norm. Canonical
Banach-space Tannery then passes a proved common summable tail through the
sum. This proves uniform convergence over the whole product divisor torus.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set
open scoped Topology BigOperators BoundedContinuousFunction

theorem signedGapArc_sub (a b : ℝ) (f g : ℝ → ℝ) (theta : Real.Angle) :
    signedGapArc a b f theta - signedGapArc a b g theta =
      signedGapArc a b (fun x => f x - g x) theta := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let t : ℝ := AddCircle.equivIco (2 * Real.pi) 0 theta
  change signedGapPath a b f t - signedGapPath a b g t =
    signedGapPath a b (fun x => f x - g x) t
  simp only [signedGapPath]
  split_ifs <;> ring

theorem norm_offDiagonalTerm_sub_le (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (omega nu : ℕ → ℂ → ℝ) (hc : ∀ k, Continuous (omega k))
    (hd : ∀ k, Continuous (nu k))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (hf : ∀ k j, j ≠ k → nu k (b j : ℂ) = nu k (a j : ℂ))
    (k j : ℕ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hbound : ∀ x ∈ Icc (a j) (b j), |omega k (x : ℂ) - nu k (x : ℂ)| ≤ epsilon) :
    ‖offDiagonalTerm a b omega hc he k j - offDiagonalTerm a b nu hd hf k j‖ ≤ epsilon := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro theta
  change |signedGapArc (a j) (b j) (offDiagonalGapFunction a omega k j) (theta j) -
    signedGapArc (a j) (b j) (offDiagonalGapFunction a nu k j) (theta j)| ≤ epsilon
  rw [signedGapArc_sub]
  apply abs_signedGapArc_le (hab j)
  intro x hx
  by_cases hj : j = k
  · simpa only [offDiagonalGapFunction, ite_eq_left hj, sub_zero, abs_zero] using hepsilon
  · simp only [offDiagonalGapFunction, ite_eq_right hj]
    have hxb := abs_le.mp (hbound x hx)
    have hab := abs_le.mp (hbound (a j) ⟨le_rfl, hab j⟩)
    apply abs_le.mpr
    constructor <;> linarith [hxb.1, hxb.2, hab.1, hab.2]

theorem tendsto_offDiagonalTerm (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (F : ℕ → ℕ → ℂ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hF : ∀ n k, Continuous (F n k)) (hc : ∀ k, Continuous (omega k))
    (heF : ∀ n k j, j ≠ k → F n k (b j : ℂ) = F n k (a j : ℂ))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (k j : ℕ)
    (hconv : TendstoUniformlyOn (fun n => F n k) (omega k) atTop
      (Complex.ofReal '' Icc (a j) (b j))) :
    Tendsto (fun n => offDiagonalTerm a b (F n) (hF n) (heF n) k j) atTop
      (𝓝 (offDiagonalTerm a b omega hc he k j)) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hsmall := Metric.tendstoUniformlyOn_iff.mp hconv (epsilon/2) (half_pos hepsilon)
  filter_upwards [hsmall] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (norm_offDiagonalTerm_sub_le a b hab (F n) omega (hF n) hc (heF n) he
    k j (half_pos hepsilon).le (fun x hx => ?_)) (by linarith : epsilon/2 < epsilon)
  have h : |F n k (x : ℂ) - omega k (x : ℂ)| < epsilon/2 := by
    rw [abs_sub_comm]
    simpa only [Real.dist_eq] using hn (x : ℂ) ⟨x, hx, rfl⟩
  exact h.le

theorem tendsto_offDiagonalSeries (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (F : ℕ → ℕ → ℂ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hF : ∀ n k, Continuous (F n k)) (hc : ∀ k, Continuous (omega k))
    (heF : ∀ n k j, j ≠ k → F n k (b j : ℂ) = F n k (a j : ℂ))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (k : ℕ) (B : ℕ → ℝ) (hBs : Summable B) (hB : ∀ j, 0 ≤ B j)
    (hbound : ∀ n j, j ≠ k → ∀ x ∈ Icc (a j) (b j),
      |F n k (x : ℂ) - F n k (a j : ℂ)| ≤ B j)
    (hconv : ∀ j, TendstoUniformlyOn (fun n => F n k) (omega k) atTop
      (Complex.ofReal '' Icc (a j) (b j))) :
    Tendsto (fun n => offDiagonalSeries a b (F n) (hF n) (heF n) k) atTop
      (𝓝 (offDiagonalSeries a b omega hc he k)) := by
  apply tendsto_tsum_of_dominated_convergence hBs
    (fun j => tendsto_offDiagonalTerm a b hab F omega hF hc heF he k j (hconv j))
  exact Eventually.of_forall (fun n j =>
    norm_offDiagonalTerm_le a b hab (F n) (hF n) (heF n) k B hB (hbound n) j)

#print axioms signedGapArc_sub
#print axioms norm_offDiagonalTerm_sub_le
#print axioms tendsto_offDiagonalTerm
#print axioms tendsto_offDiagonalSeries

end Cantor.InverseSpectral.InfiniteAbel
