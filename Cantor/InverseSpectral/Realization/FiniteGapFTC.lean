module

public import Cantor.InverseSpectral.Realization.CriticalAngularPeriod
public import Cantor.InverseSpectral.FiniteSCDensity
import all Mathlib.Basic.Complex.Basic

/-! # The actual zero period closes each finite spectral slit

The angular derivatives on the two physical half-gaps agree with the
same signed weighted polynomial. Separate genuine FTC applications at the
constructed critical angle include both singular endpoint limits. The
proved zero half-period then makes the two gap endpoints have identical
actual boundary values.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set MeasureTheory TauCeti
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def gapBoundaryDerivative (j : Fin N) (theta : ℝ) : ℂ :=
  (-I*(D.criticalGapSign j : ℂ)/2)*(D.criticalAngularDensity j theta : ℂ)

theorem continuous_gapBoundaryDerivative (j : Fin N) : Continuous (D.gapBoundaryDerivative j) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (D.continuous_criticalAngularDensity j))

theorem hasDerivAt_gapBoundary_left (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 (D.criticalAngle j)) :
    HasDerivAt (fun t => D.quasimomentumBoundary (D.node j t))
      (D.gapBoundaryDerivative j theta) theta := by
  have ht : theta∈Ioo 0 Real.pi := ⟨htheta.1,htheta.2.trans (D.criticalAngle_mem j).2⟩
  have hn := D.node_lt_criticalRoot_of_lt_angle j htheta
  have h := D.hasDerivAt_quasimomentumBoundary_node_left j ht hn
  have hd := D.criticalSCDensity_node_pullback j ht
  have hs := D.abs_critical_eval_left j ⟨(D.node_mem_Ioo_of_angle j ht.1 ht.2).1,hn⟩
  rw [hs] at hd
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hd
  push_cast at hcast
  convert h using 1
  dsimp only [gapBoundaryDerivative,criticalAngularDensity]
  push_cast
  linear_combination (-I/2)*hcast

theorem hasDerivAt_gapBoundary_right (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo (D.criticalAngle j) Real.pi) :
    HasDerivAt (fun t => D.quasimomentumBoundary (D.node j t))
      (D.gapBoundaryDerivative j theta) theta := by
  have ht : theta∈Ioo 0 Real.pi := ⟨(D.criticalAngle_mem j).1.trans htheta.1,htheta.2⟩
  have hn := D.criticalRoot_lt_node_of_angle_lt j htheta
  have h := D.hasDerivAt_quasimomentumBoundary_node_right j ht hn
  have hd := D.criticalSCDensity_node_pullback j ht
  have hs := D.abs_critical_eval_right j ⟨hn,(D.node_mem_Ioo_of_angle j ht.1 ht.2).2⟩
  rw [hs] at hd
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hd
  push_cast at hcast
  convert h using 1
  dsimp only [gapBoundaryDerivative,criticalAngularDensity]
  push_cast
  linear_combination (I/2)*hcast

theorem integral_gapBoundaryDerivative (j : Fin N) :
    (∫theta in (0 : ℝ)..Real.pi, D.gapBoundaryDerivative j theta)=0 := by
  change (∫theta in (0 : ℝ)..Real.pi,
    (-I*(D.criticalGapSign j : ℂ)/2)*(D.criticalAngularDensity j theta : ℂ))=0
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    D.criticalAngularDensity_half_period,Complex.ofReal_zero,mul_zero]

theorem quasimomentumBoundary_gap_endpoints (j : Fin N) :
    D.quasimomentumBoundary (D.right j)=D.quasimomentumBoundary (D.left j) := by
  have hc : Continuous (fun t => D.quasimomentumBoundary (D.node j t)) :=
    D.continuous_quasimomentumBoundary.comp (D.continuous_node j)
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (D.criticalAngle_mem j).1.le hc.continuousOn
    (fun theta ht => D.hasDerivAt_gapBoundary_left j ht)
    ((D.continuous_gapBoundaryDerivative j).intervalIntegrable 0 (D.criticalAngle j))
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (D.criticalAngle_mem j).2.le hc.continuousOn
    (fun theta ht => D.hasDerivAt_gapBoundary_right j ht)
    ((D.continuous_gapBoundaryDerivative j).intervalIntegrable (D.criticalAngle j) Real.pi)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((D.continuous_gapBoundaryDerivative j).intervalIntegrable (μ := volume) 0 (D.criticalAngle j))
    ((D.continuous_gapBoundaryDerivative j).intervalIntegrable (μ := volume) (D.criticalAngle j) Real.pi)
  rw [D.integral_gapBoundaryDerivative,hL,hR,D.node_zero,D.node_pi,D.node_criticalAngle] at hsplit
  exact sub_eq_zero.mp (by linear_combination hsplit)

theorem finiteQuasimomentumBoundary_gap_endpoints (j : Fin N) :
    D.finiteQuasimomentumBoundary (D.right j)=D.finiteQuasimomentumBoundary (D.left j) := by
  exact congrArg (fun w : ℂ => w-D.quasimomentumBoundary 0) (D.quasimomentumBoundary_gap_endpoints j)

#print axioms continuous_gapBoundaryDerivative
#print axioms hasDerivAt_gapBoundary_left
#print axioms hasDerivAt_gapBoundary_right
#print axioms integral_gapBoundaryDerivative
#print axioms quasimomentumBoundary_gap_endpoints
#print axioms finiteQuasimomentumBoundary_gap_endpoints

end Cantor.InverseSpectral.Realization.FiniteGapData
