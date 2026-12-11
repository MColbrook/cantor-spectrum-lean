module

public import Cantor.InverseSpectral.Realization.FiniteBoundaryDerivative
public import Cantor.InverseSpectral.Realization.CriticalSigns

/-! # Constructed critical angle and the actual zero half-gap period -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

@[simp] theorem node_pi (j : Fin N) : D.node j Real.pi=D.right j := by simp [node];ring

theorem node_strictMonoOn (j : Fin N) : StrictMonoOn (D.node j) (Icc 0 Real.pi) := by
  intro u hu v hv huv
  have hcos := Real.strictAntiOn_cos hu hv huv
  have hw := D.width_pos j
  dsimp only [node]
  nlinarith

theorem exists_criticalAngle (j : Fin N) :
    ∃theta∈Ioo 0 Real.pi, D.node j theta=D.criticalRoot j := by
  apply intermediate_value_Ioo Real.pi_pos.le (D.continuous_node j).continuousOn
  simpa only [D.node_zero,D.node_pi] using D.criticalRoot_mem j

def criticalAngle (j : Fin N) : ℝ := (D.exists_criticalAngle j).choose

theorem criticalAngle_mem (j : Fin N) : D.criticalAngle j∈Ioo 0 Real.pi :=
  (D.exists_criticalAngle j).choose_spec.1

@[simp] theorem node_criticalAngle (j : Fin N) : D.node j (D.criticalAngle j)=D.criticalRoot j :=
  (D.exists_criticalAngle j).choose_spec.2

theorem node_lt_criticalRoot_of_lt_angle (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 (D.criticalAngle j)) : D.node j theta<D.criticalRoot j := by
  rw [← D.node_criticalAngle j]
  exact D.node_strictMonoOn j ⟨htheta.1.le,htheta.2.le.trans (D.criticalAngle_mem j).2.le⟩
    (Ioo_subset_Icc_self (D.criticalAngle_mem j)) htheta.2

theorem criticalRoot_lt_node_of_angle_lt (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo (D.criticalAngle j) Real.pi) : D.criticalRoot j<D.node j theta := by
  rw [← D.node_criticalAngle j]
  exact D.node_strictMonoOn j (Ioo_subset_Icc_self (D.criticalAngle_mem j))
    ⟨(D.criticalAngle_mem j).1.le.trans htheta.1.le,htheta.2.le⟩ htheta.1

def criticalAngularDensity (j : Fin N) (theta : ℝ) : ℝ :=
  D.criticalPolynomial.eval (D.node j theta)*D.branchWeight j theta

theorem continuous_criticalAngularDensity (j : Fin N) : Continuous (D.criticalAngularDensity j) :=
  (D.criticalPolynomial.continuous.comp (D.continuous_node j)).mul (D.continuous_branchWeight j)

theorem criticalAngularDensity_reflection (j : Fin N) (theta : ℝ) :
    D.criticalAngularDensity j (2*Real.pi-theta)=D.criticalAngularDensity j theta := by
  simp [criticalAngularDensity,branchWeight,branchDenominator,node,Real.cos_two_pi_sub]

theorem criticalAngularDensity_half_period (j : Fin N) :
    (∫theta in (0 : ℝ)..Real.pi, D.criticalAngularDensity j theta)=0 := by
  have hwhole : (∫theta in (0 : ℝ)..(2*Real.pi), D.criticalAngularDensity j theta)=0 := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact D.criticalPolynomial_zero_period j
  have hsym : (∫theta in (0 : ℝ)..Real.pi, D.criticalAngularDensity j theta)=
      ∫theta in Real.pi..(2*Real.pi), D.criticalAngularDensity j theta := by
    have h := intervalIntegral.integral_comp_sub_left (D.criticalAngularDensity j) (2*Real.pi)
      (a := 0) (b := Real.pi)
    simp only [D.criticalAngularDensity_reflection,sub_zero] at h
    convert h using 1 <;> congr 1 <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((D.continuous_criticalAngularDensity j).intervalIntegrable (μ := volume) 0 Real.pi)
    ((D.continuous_criticalAngularDensity j).intervalIntegrable (μ := volume) Real.pi (2*Real.pi))
  rw [← hsym,hwhole] at hsplit
  linarith

#print axioms node_pi
#print axioms node_strictMonoOn
#print axioms exists_criticalAngle
#print axioms criticalAngle_mem
#print axioms node_criticalAngle
#print axioms node_lt_criticalRoot_of_lt_angle
#print axioms criticalRoot_lt_node_of_angle_lt
#print axioms continuous_criticalAngularDensity
#print axioms criticalAngularDensity_reflection
#print axioms criticalAngularDensity_half_period

end Cantor.InverseSpectral.Realization.FiniteGapData
