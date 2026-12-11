module

public import Cantor.InverseSpectral.Realization.Boundary.CarrierGradient
public import Cantor.InverseSpectral.Realization.Boundary.GaugeHolder

/-! # Genuine local Holder continuity of the actual infinite Martin function

Original homogeneity gives an exponent strictly between zero and one.
Nearest original carrier points turn the already proved power and actual
gradient estimates into one pair of uniform distance-gauge bounds on a
fixed ball around each original spectral point. The proved gauge mean-value
criterion gives genuine Holder continuity there, with no supplied modulus.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators NNReal

theorem boundaryPowerExponent_lt_one {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1) :
    boundaryPowerExponent (1-Real.log 2/densityBarrierDenominator kappa)<1 := by
  have hC := densityBarrierDenominator_pos hk hk1
  have hlog : Real.log (4:ℝ)≤Real.log (8/kappa) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hk).mpr (by linarith))
  have hlog4 : Real.log (4:ℝ)=2*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 2
    norm_num at h
    exact h
  have htwo : 2*Real.log 2<densityBarrierDenominator kappa := by
    dsimp only [densityBarrierDenominator]
    rw [hlog4] at hlog
    linarith
  have hdiv : Real.log 2/densityBarrierDenominator kappa<1/2 :=
    (div_lt_iff₀ hC).mpr (by linarith)
  have hq : (1/8:ℝ)<1-Real.log 2/densityBarrierDenominator kappa := by linarith
  unfold boundaryPowerExponent
  apply (div_lt_one_of_neg (Real.log_neg (by norm_num) (by norm_num))).mpr
  exact Real.log_lt_log (by norm_num) hq

theorem actual_infiniteMartin_locally_holder_at_original {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
    (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    ∃alpha : ℝ≥0,0<alpha ∧ alpha<1 ∧ ∀c∈E,∃C : ℝ≥0,
      HolderOnWith C alpha (infiniteMartin D) (ball (c:ℂ) (1/8)) := by
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator kappa
  have hq : q∈Ioo (0:ℝ) 1 := densityBarrier_contraction_mem_Ioo hk hk1
  let alpha : ℝ≥0 := ⟨boundaryPowerExponent q,(boundaryPowerExponent_pos hq).le⟩
  have halpha : 0<alpha := boundaryPowerExponent_pos hq
  have halpha1 : alpha<1 := boundaryPowerExponent_lt_one hk hk1
  refine ⟨alpha,halpha,halpha1,fun c hc => ?_⟩
  let K : Set ℂ := realCarrier E
  let d : ℂ→ℝ := fun z => infDist z K
  have hK : IsClosed K := isClosed_realCarrier hE
  have hcK : (c:ℂ)∈K := ⟨by simp,hc⟩
  have hKne : K.Nonempty := ⟨(c:ℂ),hcK⟩
  have hG0 : 0≤G := by simpa using hG 0
  let A : ℝ := (Real.sqrt (|c|+2)+1+G/2)/q
  let B : ℝ := 32*A*2^(alpha:ℝ)
  have hA : 0≤A := div_nonneg (by positivity) hq.1.le
  have hB : 0≤B := by dsimp [B];positivity
  have hdist (z : ℂ) (hz : z∈ball (c:ℂ) (1/8)) : d z<1/8 :=
    (infDist_le_dist_of_mem hcK).trans_lt hz
  have hcoef (z : ℂ) (hz : z∈ball (c:ℂ) (1/8)) (t : ℝ)
      (ht : d z=‖z-(t:ℂ)‖) : (Real.sqrt (|t|+1)+1+G/2)/q≤A := by
    have hzC : ‖z-(c:ℂ)‖<1/8 := by simpa only [mem_ball,dist_eq_norm] using hz
    have hzt : ‖z-(t:ℂ)‖<1/8 := ht ▸ hdist z hz
    have htri := dist_triangle (t:ℂ) z (c:ℂ)
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (t:ℂ) z] at htri
    have hnc := norm_sub_norm_le (t:ℂ) (c:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at hnc
    have htc : |t|+1≤|c|+2 := by linarith
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_le_sqrt htc]) hq.1.le
  have hvalue : ∀z∈ball (c:ℂ) (1/8),‖infiniteMartin D z‖≤A*(d z)^(alpha:ℝ) := by
    intro z hz
    obtain ⟨xi,hxi,hnear⟩ := hK.exists_infDist_eq_dist hKne z
    have hxireal : xi=(xi.re:ℂ) := Complex.ext (by simp) (by simp [hxi.1])
    have hnear' : d z=‖z-(xi.re:ℂ)‖ :=
      hnear.trans ((congrArg (dist z) hxireal).trans (dist_eq_norm _ _))
    rw [Real.norm_eq_abs,abs_of_nonneg (infiniteMartin_nonneg D hG z)]
    have hpow := infiniteMartin_original_boundary_power_decay hE hmin enum D labels ha hb hG hk hk1 hden
      hxi.2 (z:=z) (by rw [←hnear'];exact (hdist z hz).le.trans (by norm_num))
    rw [←hnear'] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (hcoef z hz xi.re hnear')
      (Real.rpow_nonneg infDist_nonneg _))
  have hder : ∀z∈ball (c:ℂ) (1/8),0<d z → DifferentiableAt ℝ (infiniteMartin D) z ∧
      ‖fderiv ℝ (infiniteMartin D) z‖≤B*(d z)^((alpha:ℝ)-1) := by
    intro z hz hd
    have hznot : z∉K := by
      intro hzK
      have hzero : d z=0 := infDist_zero_of_mem hzK
      rw [hzero] at hd
      exact lt_irrefl _ hd
    refine ⟨((harmonicOnNhd_infiniteMartin enum D labels ha hb hG hE hmin hU) z hznot).1.differentiableAt
      (by norm_num),?_⟩
    obtain ⟨t,ht,htnear,hgrad⟩ := exists_actual_infiniteMartin_gradient_bound hE hmin hU enum D labels
      ha hb hG hk hk1 hden hd ((hdist z hz).le.trans (by norm_num))
    have hcoef' := hcoef z hz t htnear
    have hcalc : 32/(d z)*(A*(2*d z)^(alpha:ℝ))=B*(d z)^((alpha:ℝ)-1) := by
      rw [Real.mul_rpow (by norm_num) hd.le,Real.rpow_sub_one hd.ne']
      dsimp only [B]
      ring
    apply hgrad.trans
    change 32/(d z)*(((Real.sqrt (|t|+1)+1+G/2)/q)*(2*d z)^(alpha:ℝ))≤_
    rw [←hcalc]
    gcongr
  refine ⟨⟨B,hB⟩+4*⟨A,hA⟩,?_⟩
  exact holderOnWith_of_lipschitz_gauge_power_bounds (lipschitz_infDist_pt K)
    (convex_ball (c:ℂ) (1/8)) (fun _ _ => infDist_nonneg) halpha1.le hvalue hder

#print axioms boundaryPowerExponent_lt_one
#print axioms actual_infiniteMartin_locally_holder_at_original

end Cantor.InverseSpectral.Realization.Boundary
