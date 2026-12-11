module

public import Cantor.InverseSpectral.Realization.Boundary.PowerDecay
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Actual harmonic gradient bounds from the original carrier power decay

The nearest carrier point determines a ball disjoint from the carrier.
The proved power bound controls the actual harmonic function on that ball;
Tau Ceti's genuine harmonic interior gradient estimate then bounds its
actual Frechet derivative. Nearest points are constructed from closedness
in the proper complex plane, not supplied as an original-set hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators

theorem norm_fderiv_le_of_nearest_carrier_power_bound
    {K : Set ℂ} {M : ℂ→ℝ} (hM : HarmonicOnNhd M Kᶜ)
    {z xi : ℂ} (hxi : xi∈K) (hnearest : infDist z K=dist z xi)
    {A alpha : ℝ} (hA : 0≤A) (halpha : 0≤alpha)
    (hpower : ∀w : ℂ,‖w-xi‖≤1 → ‖M w‖≤A*‖w-xi‖^alpha)
    (hd : 0< infDist z K) (hd1 : infDist z K≤1/2) :
    ‖fderiv ℝ M z‖≤32/(infDist z K)*(A*(2*infDist z K)^alpha) := by
  let d : ℝ := infDist z K
  have hball : ball z (2*(d/4))⊆Kᶜ := by
    intro w hw hwK
    have hdist : dist z w<2*(d/4) := by simpa only [mem_ball,dist_comm] using hw
    have hle : d≤dist z w := infDist_le_dist_of_mem hwK
    linarith
  have hbound : ∀w∈ball z (2*(d/4)),‖M w‖≤A*(2*d)^alpha := by
    intro w hw
    have hnear : ‖w-xi‖≤2*d := by
      have htri := dist_triangle w z xi
      have hdist : dist w z<2*(d/4) := hw
      rw [←hnearest] at htri
      rw [dist_eq_norm] at htri
      change ‖w-xi‖≤2*d
      dsimp only [d] at hdist ⊢
      linarith
    exact (hpower w (hnear.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnear halpha) hA)
  have hgrad := (hM.mono hball).norm_fderiv_le_of_norm_le hbound (show 0<d/4 by positivity)
  have hc : (2^(Module.finrank ℝ ℂ)*(Module.finrank ℝ ℂ):ℝ)/(d/4)=32/d := by
    norm_num [Complex.finrank_real_complex]
    ring
  rw [hc] at hgrad
  exact hgrad

theorem exists_actual_infiniteMartin_gradient_bound {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
    (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {z : ℂ} (hd : 0< infDist z (realCarrier E)) (hd1 : infDist z (realCarrier E)≤1/2) :
    ∃c∈E,infDist z (realCarrier E)=‖z-(c:ℂ)‖ ∧
      ‖fderiv ℝ (infiniteMartin D) z‖≤32/(infDist z (realCarrier E))*
        (((Real.sqrt (|c|+1)+1+G/2)/(1-Real.log 2/densityBarrierDenominator kappa))*
          (2*infDist z (realCarrier E))^
            (boundaryPowerExponent (1-Real.log 2/densityBarrierDenominator kappa))) := by
  have hnonempty : (realCarrier E).Nonempty := ⟨0,by simp [realCarrier,hmin.1]⟩
  obtain ⟨xi,hxi,hnearest⟩ := (isClosed_realCarrier hE).exists_infDist_eq_dist hnonempty z
  have hxireal : xi=(xi.re:ℂ) := Complex.ext (by simp) (by simp [hxi.1])
  have hnearest' : infDist z (realCarrier E)=dist z (xi.re:ℂ) :=
    hnearest.trans (congrArg (dist z) hxireal)
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator kappa
  have hq : q∈Ioo (0:ℝ) 1 := densityBarrier_contraction_mem_Ioo hk hk1
  have hG0 : 0≤G := by simpa using hG 0
  refine ⟨xi.re,hxi.2,?_,?_⟩
  · exact hnearest'.trans (dist_eq_norm _ _)
  · apply norm_fderiv_le_of_nearest_carrier_power_bound
      (harmonicOnNhd_infiniteMartin enum D labels ha hb hG hE hmin hU)
      (xi:=(xi.re:ℂ)) ⟨by simp,hxi.2⟩ hnearest'
      (div_nonneg (by positivity) hq.1.le) (boundaryPowerExponent_pos hq).le _ hd hd1
    intro w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (infiniteMartin_nonneg D hG w)]
    apply infiniteMartin_original_boundary_power_decay hE hmin enum D labels ha hb hG hk hk1 hden hxi.2
    exact hw

#print axioms norm_fderiv_le_of_nearest_carrier_power_bound
#print axioms exists_actual_infiniteMartin_gradient_bound

end Cantor.InverseSpectral.Realization.Boundary
