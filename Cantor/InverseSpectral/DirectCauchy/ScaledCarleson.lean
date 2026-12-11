module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyCarleson

/-! # The universal Denjoy Carleson estimate at every real centre and scale

The carrier is the literal affine preimage of the original closed real
set. Harmonicity, boundary vanishing and reflection symmetry are pulled
back by the actual similarity; all domain and radius factors are proved.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set Filter TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

theorem exists_uniform_scaled_denjoy_carleson_bound :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, IsClosed K → ∀c R : ℝ, 0 < R → ∀u : ℂ → ℝ,
      HarmonicOnNhd u (ball (c : ℂ) (2*R) \ realCarrier K) →
      ContinuousOn u (closedBall (c : ℂ) (2*R)) →
      (∀z ∈ closedBall (c : ℂ) (2*R), 0 ≤ u z) →
      (∀z ∈ ball (c : ℂ) (2*R) ∩ realCarrier K, u z = 0) →
      (∀z ∈ closedBall (c : ℂ) (2*R), u (conj z) = u z) →
      ∀z ∈ closedBall (c : ℂ) (R/2), u z ≤ C*u ((c : ℂ)+R • I) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_denjoy_carleson_bound
  refine ⟨C,hC,?_⟩
  intro K hK c R hR u hu huc hn hz hsym z hzc
  let T : ℂ → ℂ := fun w => (c : ℂ)+R • w
  let K' : Set ℝ := (fun t : ℝ => c+R*t) ⁻¹' K
  let f : ℂ → ℝ := u ∘ T
  have hTc : Continuous T := continuous_const.add (continuous_id.const_smul R)
  have hK' : IsClosed K' := hK.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have hcarrier (w : ℂ) : T w ∈ realCarrier K ↔ w ∈ realCarrier K' := by
    change (T w).im=0 ∧ (T w).re ∈ K ↔ w.im=0 ∧ c+R*w.re ∈ K
    dsimp only [T]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.smul_im,zero_add,
      Complex.add_re,Complex.ofReal_re,Complex.smul_re,smul_eq_mul,mul_eq_zero,hR.ne',false_or]
  have hmap (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 2) :
      T w ∈ closedBall (c : ℂ) (2*R) := by
    change dist ((c : ℂ)+R • w) (c : ℂ) ≤ 2*R
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
    have hw' : ‖w‖ ≤ 2 := mem_closedBall_zero_iff.mp hw
    nlinarith
  have hmapOpen (w : ℂ) (hw : w ∈ ball (0 : ℂ) 2) :
      T w ∈ ball (c : ℂ) (2*R) := by
    change dist ((c : ℂ)+R • w) (c : ℂ) < 2*R
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
    have hw' : ‖w‖ < 2 := mem_ball_zero_iff.mp hw
    nlinarith
  have hfh : HarmonicOnNhd f (ball 0 2 \ realCarrier K') := by
    intro w hw
    exact (harmonicAt_comp_const_add_smul_iff (c : ℂ) hR.ne').mpr
      (hu _ ⟨hmapOpen w hw.1,fun h => hw.2 ((hcarrier w).mp h)⟩)
  have hfc : ContinuousOn f (closedBall 0 2) := huc.comp hTc.continuousOn hmap
  have hfn : ∀w ∈ closedBall (0 : ℂ) 2, 0 ≤ f w := fun w hw => hn _ (hmap w hw)
  have hfz : ∀w ∈ ball (0 : ℂ) 2 ∩ realCarrier K', f w = 0 :=
    fun w hw => hz _ ⟨hmapOpen w hw.1,(hcarrier w).mpr hw.2⟩
  have hfs : ∀w ∈ closedBall (0 : ℂ) 2, f (conj w)=f w := by
    intro w hw
    have heq : T (conj w)=conj (T w) := by simp [T]
    change u (T (conj w))=u (T w)
    rw [heq]
    exact hsym _ (hmap w hw)
  let w : ℂ := R⁻¹ • (z-(c : ℂ))
  have hw : w ∈ closedBall (0 : ℂ) (1/2) := by
    rw [mem_closedBall_zero_iff]
    change ‖R⁻¹ • (z-(c : ℂ))‖ ≤ 1/2
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hz' : ‖z-(c : ℂ)‖ ≤ R/2 := by simpa only [mem_closedBall,dist_eq_norm] using hzc
    exact (mul_le_mul_of_nonneg_left hz' (inv_nonneg.mpr hR.le)).trans_eq (by field_simp)
  have hTw : T w=z := by
    dsimp only [T,w]
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul,add_sub_cancel]
  have h := hbound K' hK' f hfh hfc hfn hfz hfs w hw
  change u (T w) ≤ C*u (T I) at h
  simpa only [hTw,T] using h

#print axioms exists_uniform_scaled_denjoy_carleson_bound

end Cantor.InverseSpectral.DirectCauchy
