module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicLift

/-! # Actual boundary mass in the cones used by the Hardy maximal estimate

For a homogeneous compact carrier in [0,1], a point at height at least
twice its horizontal distance from the carrier sees a fixed proportion
of boundary mass. Large heights are handled by the actual total carrier
mass. Every averaging interval has radius at most four, so canonical
Vitali/Hardy--Littlewood estimates apply with no unproved covering premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

theorem real_volume_ball (x : ℝ) {r : ℝ} (hr : 0≤r) :
    volume (ball x r)=ENNReal.ofReal (2*r) := by
  rw [Real.ball_eq_Ioo,Real.volume_Ioo]
  congr 1
  ring

theorem cone_mass_of_near_carrier {K : Set ℝ} {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀t∈K,∀r : ℝ,0<r → r≤1 →
      ENNReal.ofReal (kappa*r)≤volume (K∩Ioo (t-r) (t+r)))
    {x y t : ℝ} (ht : t∈K) (hy : 0<y) (hy4 : y≤4) (hnear : |x-t|≤y/2) :
    ENNReal.ofReal (kappa/8)*volume (ball x y)≤volume (K∩ball x y) := by
  have hmass := hden t ht (y/4) (by linarith) (by linarith)
  have hsub : K∩Ioo (t-y/4) (t+y/4)⊆K∩ball x y := by
    rintro z ⟨hz,hzl,hzr⟩
    refine ⟨hz,?_⟩
    rw [Real.ball_eq_Ioo]
    have hdist := abs_le.mp hnear
    constructor <;> linarith [hdist.1,hdist.2]
  rw [real_volume_ball x hy.le,←ENNReal.ofReal_mul (by positivity : 0≤kappa/8)]
  have heq : kappa/8*(2*y)=kappa*(y/4) := by ring
  rw [heq]
  exact hmass.trans (measure_mono hsub)

theorem exists_uniform_cone_mass_interval {K : Set ℝ}
    (hK01 : K⊆Icc (0:ℝ) 1) (h0 : 0∈K) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀t∈K,∀r : ℝ,0<r → r≤1 →
      ENNReal.ofReal (kappa*r)≤volume (K∩Ioo (t-r) (t+r)))
    {x y : ℝ} (hx : x∈Icc (-1:ℝ) 2) (hy : 0<y)
    (hnear : ∃t∈K,|x-t|≤y/2) :
    ∃r∈Ioc (0:ℝ) 4,ENNReal.ofReal (kappa/8)*volume (ball x r)≤
      volume (K∩ball x r∩ball x y) := by
  by_cases hy4 : y≤4
  · obtain ⟨t,ht,hnt⟩ := hnear
    refine ⟨y,⟨hy,hy4⟩,?_⟩
    simpa only [inter_assoc,inter_self] using cone_mass_of_near_carrier hk hden ht hy hy4 hnt
  · have hy4 : 4<y := lt_of_not_ge hy4
    have hmem {z : ℝ} (hz : z∈K) : z∈ball x 4 ∧ z∈ball x y := by
      have hzr := hK01 hz
      constructor <;> rw [Real.ball_eq_Ioo] <;> constructor <;> linarith [hzr.1,hzr.2,hx.1,hx.2]
    have heq : K∩ball x 4∩ball x y=K := by
      apply Subset.antisymm (fun (z : ℝ) (hz : z∈K∩ball x 4∩ball x y) => hz.1.1)
      exact fun z hz => ⟨⟨hz,(hmem hz).1⟩,(hmem hz).2⟩
    refine ⟨4,⟨by norm_num,le_rfl⟩,?_⟩
    rw [heq,real_volume_ball x (by norm_num : (0:ℝ)≤4),
      ←ENNReal.ofReal_mul (by positivity : 0≤kappa/8)]
    have heqk : kappa/8*(2*4)=kappa := by ring
    rw [heqk]
    have hm := hden 0 h0 1 (by norm_num) le_rfl
    simpa only [mul_one] using hm.trans (measure_mono inter_subset_left)

#print axioms real_volume_ball
#print axioms cone_mass_of_near_carrier
#print axioms exists_uniform_cone_mass_interval

end Cantor.InverseSpectral.DirectCauchy
