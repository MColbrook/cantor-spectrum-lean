module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenBound
public import Cantor.InverseSpectral.InfiniteAbel.LocalScaleBoundaryDecay
public import Cantor.InverseSpectral.DirectCauchy.HomogeneousCompactification
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The genuine zero boundary limit at the added compactification point

The compact carrier's actual quantitative density applies at zero.
Each finite compactified Green function is a continuous subharmonic
function zero on that carrier, with the same proved local bound.
Scale-local geometric contraction therefore gives one modulus for all
stages. Its actual supremum has limit zero at the added point.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

def originalKelvinGreen (D : ∀ n, FiniteGapData n) (w : ℂ) : ℝ :=
  originalDenjoyGreen D (-1) (kelvinCoordinate w)

theorem originalKelvinGreen_eq_ciSup (D : ∀ n, FiniteGapData n) (w : ℂ) :
    originalKelvinGreen D w = ⨆ n, (D n).finiteKelvinGreen w := by
  apply congrArg (fun f : ℕ → ℝ => ⨆ n, f n)
  funext n
  exact ite_eq_left (D n).negative_one_mem_unboundedDenjoyDomain

theorem originalKelvinGreen_zero (D : ∀ n, FiniteGapData n) : originalKelvinGreen D 0 = 0 := by
  rw [originalKelvinGreen_eq_ciSup]
  simp only [FiniteGapData.finiteKelvinGreen_zero, ciSup_const]

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hk hk1 hden

theorem finiteKelvinGreen_uniform_zero_modulus :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m n : ℕ, ∀ w : ℂ, ‖w‖ ≤ (1/2 : ℝ)/(8 : ℝ)^m →
      (D n).finiteKelvinGreen w ≤ M*(1-Real.log 2/densityBarrierDenominator (kappa^2/100))^m := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  obtain ⟨M, hM, hbound⟩ := finiteKelvinGreen_common_bound enum D labels ha hb hE hmin hk hden0
  have hη : 0 < kappa^2/100 := by positivity
  have hη1 : kappa^2/100 ≤ 1 := by nlinarith
  have hK : IsClosed (compactSpectrum E) := isClosed_compactSpectrum hE hmin
  have hKden : ∀ r : ℝ, 0 < r → r ≤ (1/2 : ℝ) →
      ENNReal.ofReal ((kappa^2/100)*r) ≤ volume (compactSpectrum E ∩ Ioo (0-r) (0+r)) := by
    intro r hr hrR
    exact compactSpectrum_density hE hmin hk hk1 hden (Or.inl rfl) hr (hrR.trans (by norm_num))
  have hsubK (n : ℕ) : compactSpectrum E ⊆ compactSpectrum (D n).finiteBands := by
    rintro x (rfl | ⟨a, haE, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, labeled_prefix_bands_contains_original hmin enum D labels ha hb n haE, rfl⟩
  refine ⟨M, hM, fun m n w hw => ?_⟩
  have hdecay := local_scale_homogeneous_boundary_geometric_decay hK (by norm_num : (0 : ℝ) < 1/2)
    hη hη1 hKden ((D n).subharmonicOn_finiteKelvinGreen.mono (subset_univ _))
    (D n).continuous_finiteKelvinGreen
    (fun ξ hξ _ => (D n).finiteKelvinGreen_zero_on_carrier ⟨hξ.1, hsubK n hξ.2⟩)
    hM (fun z hz => hbound n z (by simpa only [ofReal_zero, sub_zero] using hz)) m w
    (by simpa only [ofReal_zero, sub_zero] using hw)
  exact hdecay

theorem originalKelvinGreen_tendsto_zero : Tendsto (originalKelvinGreen D) (𝓝 (0 : ℂ)) (𝓝 0) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  obtain ⟨M, hM, hmod⟩ := finiteKelvinGreen_uniform_zero_modulus enum D labels ha hb hE hmin hk hk1 hden
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator (kappa^2/100)
  have hη : 0 < kappa^2/100 := by positivity
  have hη1 : kappa^2/100 ≤ 1 := by nlinarith
  have hq : q ∈ Ioo (0 : ℝ) 1 := densityBarrier_contraction_mem_Ioo hη hη1
  have hp : Tendsto (fun m : ℕ => M*q^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul M
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hp).2 (epsilon/2) (half_pos hepsilon)).exists
  have hδ : 0 < (1/2 : ℝ)/(8 : ℝ)^m := by positivity
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with w hw
  have hnorm : ‖w‖ ≤ (1/2 : ℝ)/(8 : ℝ)^m :=
    (by simpa only [mem_ball, dist_zero_right] using hw : ‖w‖ < (1/2 : ℝ)/(8 : ℝ)^m).le
  have hle : originalKelvinGreen D w ≤ M*q^m := by
    rw [originalKelvinGreen_eq_ciSup]
    exact ciSup_le (fun n => hmod m n w hnorm)
  have hnonneg : 0 ≤ originalKelvinGreen D w :=
    originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 (-1) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt (hm.trans (half_lt_self hepsilon))

#print axioms originalKelvinGreen_eq_ciSup
#print axioms originalKelvinGreen_zero
#print axioms finiteKelvinGreen_uniform_zero_modulus
#print axioms originalKelvinGreen_tendsto_zero

end Cantor.InverseSpectral.InfiniteAbel
