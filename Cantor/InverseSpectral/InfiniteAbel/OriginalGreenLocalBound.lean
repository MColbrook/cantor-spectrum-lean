module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenBounds

/-! # A genuine common local bound away from the original Green pole

The logarithmic majorant is estimated directly on a closed ball avoiding
its pole. Its boundary measure is the literal positive Lebesgue piece in
[-1,1]. This does not assume continuity of a logarithmic potential on its
support. The same bound holds for every actual finite Green stage.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

theorem logGreenMajorant_locally_bounded_of_unit_support {A : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ Icc (-1) 1) (hm : 0 < volume.real A)
    (p d : ℝ) {ξ : ℂ} (hξ : ξ ≠ (p : ℂ)) :
    ∃ R : ℝ, 0 < R ∧ R < ‖ξ-(p : ℂ)‖ ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ z : ℂ, ‖z-ξ‖ ≤ R → logGreenMajorant A p d z ≤ M := by
  let R : ℝ := ‖ξ-(p : ℂ)‖/2
  have hn : 0 < ‖ξ-(p : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hξ)
  have hR : 0 < R := half_pos hn
  let B : ℝ := ‖ξ‖+R+1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).isBounded.subset hsub
  let M₀ : ℝ := 1+Real.log (8*d/volume.real A)+Real.log B-Real.log R
  refine ⟨R, hR, by dsimp only [R]; linarith, max 0 M₀, le_max_left _ _, ?_⟩
  intro z hz
  have hlog : Real.log R ≤ Real.log ‖z-(p : ℂ)‖ := by
    apply Real.log_le_log hR
    have htri : ‖ξ-(p : ℂ)‖ ≤ ‖z-ξ‖+‖z-(p : ℂ)‖ := by
      simpa only [sub_add_sub_cancel, norm_sub_rev ξ z] using
        norm_add_le (ξ-z) (z-(p : ℂ))
    dsimp only [R] at hz ⊢
    linarith
  have hpot : boundaryLogPotential A z ≤ Real.log B :=
    boundaryLogPotential_le_log_of_distance_le hA hb hm hB (fun a ha => by
      have ha1 : ‖(a : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_eq_abs]
        exact abs_le.mpr (hsub ha)
      have htri : ‖z-(a : ℂ)‖ ≤ ‖z-ξ‖+‖ξ-(a : ℂ)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z-ξ) (ξ-(a : ℂ))
      have hξa : ‖ξ-(a : ℂ)‖ ≤ ‖ξ‖+1 := (norm_sub_le _ _).trans (add_le_add le_rfl ha1)
      dsimp only [B]
      linarith)
  have hle : logGreenMajorant A p d z ≤ M₀ := by
    dsimp only [logGreenMajorant, M₀]
    linarith
  exact hle.trans (le_max_right _ _)

theorem subharmonicOn_originalGreenStage (D : ∀ n, FiniteGapData n) (p : ℝ) (n : ℕ) :
    SubharmonicOn (originalGreenStage D p n) {(p : ℂ)}ᶜ := by
  classical
  by_cases hp : (p : ℂ) ∈ (D n).unboundedDenjoyDomain
  · have heq : originalGreenStage D p n = (D n).finiteDenjoyGreen p :=
      funext (fun _ => ite_eq_left hp)
    rw [heq]
    refine ⟨(D n).continuousOn_finiteDenjoyGreen hp, fun z hz => ?_⟩
    by_cases hzK : z ∈ (D n).complexFiniteBands
    · apply Filter.Eventually.frequently
      apply Filter.Eventually.of_forall
      intro r
      rw [(D n).finiteDenjoyGreen_eq_zero_on_carrier p hzK]
      exact average_nonneg ((D n).finiteDenjoyGreen_nonneg hp)
    · exact ((D n).harmonicOnNhd_finiteDenjoyGreen hp).subharmonicOn.frequently_le_setAverage
        z ⟨hzK, hz⟩
  · have heq : originalGreenStage D p n = fun _ : ℂ => (0 : ℝ) :=
      funext (fun _ => ite_eq_right hp)
    rw [heq]
    exact (harmonicOnNhd_const (0 : ℝ)).subharmonicOn

theorem originalGreenStages_common_local_bound {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))
    (p : ℝ) {ξ : ℂ} (hξ : ξ ≠ (p : ℂ)) :
    ∃ R : ℝ, 0 < R ∧ R < ‖ξ-(p : ℂ)‖ ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ n : ℕ, ∀ z : ℂ, ‖z-ξ‖ ≤ R → originalGreenStage D p n z ≤ M := by
  let A : Set ℝ := E ∩ Icc (-1) 1
  have hA : MeasurableSet A := hE.measurableSet.inter measurableSet_Icc
  have hm : 0 < volume.real A := by
    have hmass := homogeneous_interval_mass hE (c := 0) (r := 1) (by norm_num) hk
      (by simpa only [mul_one, zero_sub, zero_add] using hden)
    exact hk.trans_le (by simpa only [A, mul_one, zero_sub, zero_add] using hmass)
  let d : ℝ := |p|+1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hinterval : A ⊆ Icc (p-2*d) (p+2*d) := by
    intro x hx
    dsimp only [d]
    constructor <;> linarith [hx.2.1, hx.2.2, le_abs_self p, neg_le_abs p, abs_nonneg p]
  obtain ⟨R, hR, hRp, M, hM, hbound⟩ :=
    logGreenMajorant_locally_bounded_of_unit_support hA (fun _ hx => hx.2) hm p d hξ
  refine ⟨R, hR, hRp, M, hM, fun n z hz => ?_⟩
  have hzp : z ≠ (p : ℂ) := by
    intro heq
    have : ‖ξ-(p : ℂ)‖ ≤ R := by simpa only [heq, norm_sub_rev] using hz
    exact hRp.not_ge this
  exact (originalGreenStage_le_logGreenMajorant D hA hd
    (fun n x hx => labeled_prefix_bands_contains_original hmin enum D labels ha hb n hx.1)
    hinterval hm n hzp).trans (hbound z hz)

#print axioms logGreenMajorant_locally_bounded_of_unit_support
#print axioms subharmonicOn_originalGreenStage
#print axioms originalGreenStages_common_local_bound

end Cantor.InverseSpectral.InfiniteAbel
