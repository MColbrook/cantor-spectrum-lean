module

public import Cantor.InverseSpectral.DirectCauchy.ReferenceCircleHarnack

/-! # A genuine universal lower comparison with paired local Green functions

Two actual pole circles remove both Green singularities. The genuine
reference-circle Harnack estimate controls the new boundary; actual
regular-domain Green values vanish on the original boundary. The bounded
maximum principle proves the full lower comparison, with no supplied
harmonic measure or boundary Harnack estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set TauCeti InnerProductSpace
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

theorem exists_uniform_denjoy_green_lower_comparison :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, ∀hK : IsClosed K,
      (∀ξ ∈ frontier (denjoyBallDomain K hK 8 : Set ℂ), ∃w : ℂ → ℝ,
        IsBarrier (denjoyBallDomain K hK 8 : Set ℂ) ξ w) →
      ∀u : ℂ → ℝ,
        HarmonicOnNhd u (ball 0 32 \ realCarrier K) →
        ContinuousOn u (closedBall 0 32) →
        (∀z ∈ closedBall (0 : ℂ) 32, 0 ≤ u z) →
        (∀z ∈ closedBall (0 : ℂ) 32, u (conj z)=u z) →
        ∀p ∈ denjoyBallDomain K hK 8, ‖p‖ ≤ (1/8 : ℝ) →
          u (2*I)*(perronGreen (denjoyBallDomain K hK 8) (2*I) p +
            perronGreen (denjoyBallDomain K hK 8) (-2*I) p) ≤ C*u p := by
  obtain ⟨C0,hC0,hcircle⟩ := exists_uniform_reference_circle_comparison
  let C : ℝ := C0*localGreenPairBound
  have hC : 1 ≤ C := by
    simpa only [C,one_mul] using mul_le_mul hC0 one_le_localGreenPairBound
      (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ C0)
  have hB0 : 0 ≤ localGreenPairBound := zero_le_one.trans one_le_localGreenPairBound
  refine ⟨C,hC,?_⟩
  intro K hK hreg u hu huc hn hsym
  let Ω := denjoyBallDomain K hK 8
  let S := referencePoleRegion K hK
  let P : ℂ → ℝ := fun z => perronGreen Ω (2*I) z+perronGreen Ω (-2*I) z
  have hΩb : IsBounded (Ω : Set ℂ) := isBounded_ball.subset sdiff_subset
  have hSb : IsBounded (S : Set ℂ) := hΩb.subset sdiff_subset
  have hq := reference_poles_mem_denjoyBall K hK
  have hcS := closure_referencePoleRegion_subset K hK
  have hneq (z q : ℂ) (hd : (1/4 : ℝ) ≤ dist z q) : z ≠ q := by
    intro heq
    rw [heq,dist_self] at hd
    norm_num at hd
  have hplus (z : ℂ) (hz : z ∈ closure (S : Set ℂ)) : z ∈ closure (Ω : Set ℂ) \ {2*I} :=
    ⟨(hcS hz).1,hneq z (2*I) (hcS hz).2.1⟩
  have hminus (z : ℂ) (hz : z ∈ closure (S : Set ℂ)) : z ∈ closure (Ω : Set ℂ) \ {-2*I} :=
    ⟨(hcS hz).1,hneq z (-2*I) (hcS hz).2.2⟩
  have hPc : ContinuousOn P (closure (S : Set ℂ)) :=
    ((continuousOn_perronGreen_regular_domain hΩb hreg hq.1).mono hplus).add
      ((continuousOn_perronGreen_regular_domain hΩb hreg hq.2).mono hminus)
  have hPH : HarmonicOnNhd P S := by
    intro z hz
    exact (harmonicOnNhd_perronGreen Ω.isOpen hΩb hq.1 z
      ⟨hz.1,(hplus z (subset_closure hz)).2⟩).add
        (harmonicOnNhd_perronGreen Ω.isOpen hΩb hq.2 z
          ⟨hz.1,(hminus z (subset_closure hz)).2⟩)
  have hcl32 : closure (S : Set ℂ) ⊆ closedBall (0 : ℂ) 32 := by
    intro z hz
    have h := (hcS hz).1
    rw [closure_denjoyBallDomain K hK (by norm_num)] at h
    exact closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 32) h
  have huS : HarmonicOnNhd u S := hu.mono (fun z hz =>
    ⟨ball_subset_ball (by norm_num : (8 : ℝ) ≤ 32) hz.1.1,hz.1.2⟩)
  have huH : HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 32) := by
    intro z hz
    exact hu z ⟨hz.2,fun hc => hz.1.ne' hc.1⟩
  have hnref : 0 ≤ u (2*I) := hn _ (by norm_num [norm_mul])
  have hf : HarmonicOnNhd (fun z => u (2*I)*P z) S := by
    have ht : HarmonicOnNhd (u (2*I) • P) S := hPH.const_smul
    simpa only [Pi.smul_apply,smul_eq_mul] using! ht
  have hg : HarmonicOnNhd (fun z => C*u z) S := by
    have ht : HarmonicOnNhd (C • u) S := huS.const_smul
    simpa only [Pi.smul_apply,smul_eq_mul] using! ht
  have hfc : ContinuousOn (fun z => u (2*I)*P z) (closure (S : Set ℂ)) := by
    simpa only [Pi.mul_apply] using! continuousOn_const.mul hPc
  have hgc : ContinuousOn (fun z => C*u z) (closure (S : Set ℂ)) := by
    simpa only [Pi.mul_apply] using! continuousOn_const.mul (huc.mono hcl32)
  have hbd : ∀z ∈ frontier (S : Set ℂ), u (2*I)*P z ≤ C*u z := by
    intro z hz
    have hzs := frontier_subset_closure hz
    rcases referencePoleRegion_frontier K hK hz with hΩ | ⟨hzΩ,hzCircle⟩
    · obtain ⟨w,hw⟩ := hreg z hΩ
      have hzero : P z=0 := by
        dsimp only [P]
        rw [perronGreen_eq_zero_of_isBarrier Ω.isOpen hΩb hq.1 hΩ hw,
          perronGreen_eq_zero_of_isBarrier Ω.isOpen hΩb hq.2 hΩ hw,zero_add]
      rw [hzero,mul_zero]
      exact mul_nonneg (zero_le_one.trans hC) (hn z (hcl32 hzs))
    · have hpB : P z ≤ localGreenPairBound :=
        local_green_pair_le hK (hcS hzs).1 (hcS hzs).2.1 (hcS hzs).2.2
      have hcz := hcircle u huH hn hsym z hzCircle
      calc
        u (2*I)*P z ≤ u (2*I)*localGreenPairBound := mul_le_mul_of_nonneg_left hpB hnref
        _ ≤ (C0*u z)*localGreenPairBound := mul_le_mul_of_nonneg_right hcz hB0
        _ = C*u z := by dsimp only [C]; ring
  intro p hp hpn
  have hps := mem_referencePoleRegion_of_small hK hp hpn
  exact hf.subharmonicOn.le_of_le_frontier S.isOpen hSb hfc hg hgc hbd p (subset_closure hps)

#print axioms exists_uniform_denjoy_green_lower_comparison

end Cantor.InverseSpectral.DirectCauchy
