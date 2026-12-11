module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenBounds

/-! # Actual exterior boundedness of every real-pole Green potential

The genuine common logarithmic majorant is bounded outside a fixed disc:
the boundary logarithmic potential is at most log twice the pole
distance, so its growth cancels the pole logarithm. This is only an
exterior bound; no unproved zero limit at infinity is asserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

theorem logGreenMajorant_exterior_le {A : Set ℝ} (hA : MeasurableSet A)
    {p d : ℝ} (hd : 0<d) (hsub : A⊆Icc (p-2*d) (p+2*d)) (hm : 0<volume.real A)
    {z : ℂ} (hz : 4*d≤‖z-(p : ℂ)‖) :
    logGreenMajorant A p d z≤1+Real.log (8*d/volume.real A)+Real.log 2 := by
  have hn : 0<‖z-(p : ℂ)‖ := by linarith
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (p-2*d) (p+2*d))).isBounded.subset hsub
  have hL := boundaryLogPotential_le_log_of_distance_le hA hb hm
    (by positivity : 0<2*‖z-(p : ℂ)‖) (z := z) (fun t ht=>by
      have htp := norm_boundary_sub_center_le (hsub ht)
      have htri := norm_sub_le_norm_sub_add_norm_sub z (p : ℂ) (t : ℂ)
      rw [norm_sub_rev (p : ℂ) (t : ℂ)] at htri
      linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) (ne_of_gt hn)] at hL
  dsimp only [logGreenMajorant]
  linarith

theorem exists_exterior_originalGreen_bound {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
    (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0<kappa)
    (hden : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1)) (p : ℝ) :
    ∃R M : ℝ,0<R ∧ 0≤M ∧ ∀z : ℂ,R≤‖z‖ → originalDenjoyGreen D p z≤M := by
  let A : Set ℝ := E∩Icc (-1) 1
  have hA : MeasurableSet A := hE.measurableSet.inter measurableSet_Icc
  have hm : 0<volume.real A := by
    have hmass := homogeneous_interval_mass hE (c := 0) (r := 1) (by norm_num) hk
      (by simpa only [mul_one,zero_sub,zero_add] using hden)
    exact hk.trans_le (by simpa only [A,mul_one,zero_sub,zero_add] using hmass)
  let d : ℝ := |p|+1
  have hd : 0<d := by dsimp only [d];positivity
  have hsub : A⊆Icc (p-2*d) (p+2*d) := by
    intro t ht
    dsimp only [d]
    constructor <;> linarith [ht.2.1,ht.2.2,le_abs_self p,neg_le_abs p,abs_nonneg p]
  let C : ℝ := 1+Real.log (8*d/volume.real A)+Real.log 2
  refine ⟨4*d+|p|,max C 0,by positivity,le_max_right _ _,?_⟩
  intro z hz
  have htri : ‖z‖≤‖z-(p : ℂ)‖+|p| := by
    simpa only [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (z-(p : ℂ)) (p : ℂ)
  have hdist : 4*d≤‖z-(p : ℂ)‖ := by linarith
  have hzp : z≠(p : ℂ) := by
    intro heq
    rw [heq,sub_self,norm_zero] at hdist
    linarith
  apply le_trans (b := logGreenMajorant A p d z)
  · apply ciSup_le
    intro n
    exact originalGreenStage_le_logGreenMajorant D hA hd
      (fun m t ht=>labeled_prefix_bands_contains_original hmin enum D labels ha hb m ht.1) hsub hm n hzp
  · exact (logGreenMajorant_exterior_le hA hd hsub hm hdist).trans (le_max_left _ _)

#print axioms logGreenMajorant_exterior_le
#print axioms exists_exterior_originalGreen_bound

end Cantor.InverseSpectral.InfiniteAbel
