module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenExhaustion

/-! # Original-data boundedness and actual convergence of the Green exhaustion

Original positive density at zero supplies one fixed bounded positive
boundary piece. The genuine common logarithmic majorant makes the Green
supremum finite at every point. Actual monotonicity gives convergence,
nonnegativity and literal zero boundary values on the original carrier.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))

include ha hb hE hmin hk hden

theorem originalGreen_range_bddAbove (p : ℝ) (z : ℂ) :
    BddAbove (range (fun n => originalGreenStage D p n z)) := by
  let A : Set ℝ := E ∩ Icc (-1) 1
  have hA : MeasurableSet A := hE.measurableSet.inter measurableSet_Icc
  have hm : 0 < volume.real A := by
    have hmass := homogeneous_interval_mass hE (c := 0) (r := 1) (by norm_num) hk
      (by simpa only [mul_one, zero_sub, zero_add] using hden)
    exact hk.trans_le (by simpa only [A, mul_one, zero_sub, zero_add] using hmass)
  let d : ℝ := |p|+1
  have hd : 0 < d := by dsimp only [d]; positivity
  apply bddAbove_originalGreenStages D hA hd
    (fun n x hx => labeled_prefix_bands_contains_original hmin enum D labels ha hb n hx.1) ?_ hm
  intro x hx
  dsimp only [d]
  constructor <;> linarith [hx.2.1, hx.2.2, le_abs_self p, neg_le_abs p, abs_nonneg p]

theorem originalDenjoyGreen_nonneg (p : ℝ) (z : ℂ) : 0 ≤ originalDenjoyGreen D p z :=
  (originalGreenStage_nonneg D p 0 z).trans (le_ciSup
    (originalGreen_range_bddAbove enum D labels ha hb hE hmin hk hden p z) 0)

theorem tendsto_originalGreenStages (p : ℝ) (z : ℂ) :
    Tendsto (fun n => originalGreenStage D p n z) atTop (𝓝 (originalDenjoyGreen D p z)) :=
  tendsto_atTop_ciSup (monotone_originalGreenStage enum D labels ha hb p z)
    (originalGreen_range_bddAbove enum D labels ha hb hE hmin hk hden p z)

omit ha hb hE hmin hk hden in
theorem originalDenjoyGreen_self (p : ℝ) : originalDenjoyGreen D p (p : ℂ) = 0 := by
  simp only [originalDenjoyGreen, originalGreenStage_self, ciSup_const]

omit hE hk hden in
theorem originalDenjoyGreen_zero_on_original (p : ℝ) {z : ℂ} (hz : z ∈ realCarrier E) :
    originalDenjoyGreen D p z = 0 := by
  have hzero (n : ℕ) : originalGreenStage D p n z = 0 := by
    classical
    unfold originalGreenStage
    split_ifs
    · exact (D n).finiteDenjoyGreen_eq_zero_on_carrier p ⟨hz.1,
        labeled_prefix_bands_contains_original hmin enum D labels ha hb n hz.2⟩
    · rfl
  simp only [originalDenjoyGreen, hzero, ciSup_const]

#print axioms originalGreen_range_bddAbove
#print axioms originalDenjoyGreen_nonneg
#print axioms tendsto_originalGreenStages
#print axioms originalDenjoyGreen_self
#print axioms originalDenjoyGreen_zero_on_original

end Cantor.InverseSpectral.InfiniteAbel
