module

public import Cantor.InverseSpectral.InfiniteAbel.FiniteKelvinGreen
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenLocalBound

/-! # An actual genus-independent bound near the added compactification point

For |z+1| at least one, the fixed boundary piece in [-1,1] is at distance
at most 3|z+1|. The logarithmic terms therefore cancel with a literal
constant bound. Under inversion this gives one bound for every finite
Green function in a fixed neighbourhood of the added point zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

theorem logGreenMajorant_negative_one_le_far {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Icc (-1) 1) (hm : 0 < volume.real A) {z : ℂ} (hfar : 1 ≤ ‖z+1‖) :
    logGreenMajorant A (-1) 2 z ≤ 1+Real.log (16/volume.real A)+Real.log 3 := by
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).isBounded.subset hsub
  have hn : 0 < ‖z+1‖ := zero_lt_one.trans_le hfar
  have hpot := boundaryLogPotential_le_log_of_distance_le hA hb hm
    (by positivity : 0 < 3*‖z+1‖) (fun a ha => by
      have ha1 : ‖(a : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_eq_abs]
        exact abs_le.mpr (hsub ha)
      have ha2 : ‖(a : ℂ)+1‖ ≤ 2 := by
        have h := norm_add_le (a : ℂ) 1
        rw [norm_one] at h
        linarith
      have htri : ‖z-(a : ℂ)‖ ≤ ‖z+1‖+‖(a : ℂ)+1‖ := by
        have h := norm_sub_le (z+1) ((a : ℂ)+1)
        simpa only [add_sub_add_right_eq_sub] using h
      linarith)
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hn.ne'] at hpot
  dsimp only [logGreenMajorant]
  rw [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add]
  norm_num only [show (8 : ℝ)*2 = 16 by norm_num]
  linarith

theorem finiteKelvinGreen_common_bound {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ w : ℂ, ‖w‖ ≤ (1/2 : ℝ) → (D n).finiteKelvinGreen w ≤ M := by
  let A : Set ℝ := E ∩ Icc (-1) 1
  have hA : MeasurableSet A := hE.measurableSet.inter measurableSet_Icc
  have hm : 0 < volume.real A := by
    have hmass := homogeneous_interval_mass hE (c := 0) (r := 1) (by norm_num) hk
      (by simpa only [mul_one, zero_sub, zero_add] using hden)
    exact hk.trans_le (by simpa only [A, mul_one, zero_sub, zero_add] using hmass)
  let M₀ : ℝ := 1+Real.log (16/volume.real A)+Real.log 3
  refine ⟨max 0 M₀, le_max_left _ _, fun n w hwR => ?_⟩
  by_cases hw : w = 0
  · rw [hw, (D n).finiteKelvinGreen_zero]
    exact le_max_left _ _
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hfar : 1 ≤ ‖kelvinCoordinate w+1‖ := by
    have heq : kelvinCoordinate w+1 = w⁻¹ := by dsimp only [kelvinCoordinate]; ring
    rw [heq, norm_inv, inv_eq_one_div, le_div_iff₀ hnw, one_mul]
    linarith
  have hsub : A ⊆ (D n).finiteBands ∩ Icc ((-1 : ℝ)-2*2) ((-1 : ℝ)+2*2) := by
    intro a haA
    refine ⟨labeled_prefix_bands_contains_original hmin enum D labels ha hb n haA.1, ?_⟩
    constructor <;> linarith [haA.2.1, haA.2.2]
  have hne : kelvinCoordinate w ≠ ((-1 : ℝ) : ℂ) := by
    simpa only [ofReal_neg, ofReal_one] using kelvinCoordinate_ne_negative_one hw
  have hfirst := (D n).finiteDenjoyGreen_le_logGreenMajorant hA (by norm_num : (0 : ℝ) < 2)
    hsub hm (D n).negative_one_mem_unboundedDenjoyDomain hne
  have hsecond := logGreenMajorant_negative_one_le_far hA (fun _ hx => hx.2) hm hfar
  exact (hfirst.trans hsecond).trans (le_max_right _ _)

#print axioms logGreenMajorant_negative_one_le_far
#print axioms finiteKelvinGreen_common_bound

end Cantor.InverseSpectral.InfiniteAbel
