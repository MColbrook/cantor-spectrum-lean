module

public import Cantor.InverseSpectral.Realization.CriticalPolynomial
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial

/-! # Actual critical roots in the open finite gaps

The first moment method is applied to the genuine angular gap integral,
avoiding its three endpoint angles. Connectedness and positive branch
weights put a real zero in the open physical gap.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Filter MeasureTheory Polynomial Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem node_mem_Ioo_of_angle (j : Fin N) {theta : ℝ}
    (h0 : 0<theta) (hpi : theta<Real.pi) :
    D.node j theta∈Ioo (D.left j) (D.right j) := by
  have hlo : -1<Real.cos theta := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi
  have hhi : Real.cos theta<1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ)≤0) hpi.le h0
  have hw := D.width_pos j
  dsimp only [node]
  constructor <;> nlinarith

theorem node_mem_Ioo_of_angle_not_special (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 (2*Real.pi)) (hpi : theta≠Real.pi) :
    D.node j theta∈Ioo (D.left j) (D.right j) := by
  rcases lt_or_gt_of_ne hpi with hlo|hhi
  · exact D.node_mem_Ioo_of_angle j htheta.1 hlo
  · have h := D.node_mem_Ioo_of_angle j (theta := 2*Real.pi-theta)
      (by linarith [htheta.2]) (by linarith)
    simpa only [node,Real.cos_two_pi_sub] using h

theorem exists_gap_root_of_zero_period (p : ℝ[X]) (j : Fin N)
    (hzero : (∫theta in Ioc 0 (2*Real.pi),
      p.eval (D.node j theta)*D.branchWeight j theta)=0) :
    ∃x∈Ioo (D.left j) (D.right j), p.eval x=0 := by
  let mu : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  let exceptional : Set ℝ := (Ioo 0 (2*Real.pi))ᶜ∪{Real.pi}
  have hmunz : mu≠0 := by
    intro heq
    have h := congrArg (fun nu : Measure ℝ => nu univ) heq
    simp only [mu,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      Measure.coe_zero,Pi.zero_apply] at h
    exact (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ)<2*Real.pi)).ne' h
  have hex : mu exceptional=0 := by
    dsimp only [mu]
    rw [Measure.restrict_apply (measurableSet_Ioo.compl.union (measurableSet_singleton _))]
    apply measure_mono_null (t := {2*Real.pi}∪{Real.pi})
    · intro theta htheta
      rcases htheta.1 with hnot|heq
      · left
        simp only [mem_singleton_iff]
        have hI := htheta.2
        by_contra hne
        exact hnot ⟨hI.1,lt_of_le_of_ne hI.2 hne⟩
      · exact Or.inr heq
    · exact ((Set.finite_singleton _).union (Set.finite_singleton _)).measure_zero volume
  have hc : Continuous (fun theta => p.eval (D.node j theta)*D.branchWeight j theta) :=
    (p.continuous.comp (D.continuous_node j)).mul (D.continuous_branchWeight j)
  have hi : Integrable (fun theta => p.eval (D.node j theta)*D.branchWeight j theta) mu :=
    hc.integrableOn_Ioc
  have havg : (⨍theta, p.eval (D.node j theta)*D.branchWeight j theta ∂mu)=0 := by
    rw [average_eq]
    change (mu.real univ)⁻¹ • (∫theta in Ioc 0 (2*Real.pi),
      p.eval (D.node j theta)*D.branchWeight j theta)=0
    rw [hzero,smul_zero]
  obtain ⟨u,hu,huv⟩ := exists_notMem_null_le_average hmunz hi hex
  obtain ⟨v,hv,hvv⟩ := exists_notMem_null_average_le hmunz hi hex
  have humem : D.node j u∈Ioo (D.left j) (D.right j) :=
    D.node_mem_Ioo_of_angle_not_special j
      (by exact not_not.mp (fun h => hu (Or.inl h)))
      (by exact fun h => hu (Or.inr h))
  have hvmem : D.node j v∈Ioo (D.left j) (D.right j) :=
    D.node_mem_Ioo_of_angle_not_special j
      (by exact not_not.mp (fun h => hv (Or.inl h)))
      (by exact fun h => hv (Or.inr h))
  rw [havg] at huv hvv
  have hule : p.eval (D.node j u)≤0 :=
    le_of_not_gt (fun h => (mul_pos h (D.branchWeight_pos j u)).not_ge huv)
  have hvge : 0≤p.eval (D.node j v) :=
    (mul_nonneg_iff_of_pos_right (D.branchWeight_pos j v)).mp hvv
  exact isPreconnected_Ioo.intermediate_value₂ humem hvmem p.continuous.continuousOn
    continuousOn_const hule hvge

theorem exists_critical_root (j : Fin N) :
    ∃x∈Ioo (D.left j) (D.right j), D.criticalPolynomial.eval x=0 :=
  D.exists_gap_root_of_zero_period D.criticalPolynomial j (D.criticalPolynomial_zero_period j)

def criticalRoot (j : Fin N) : ℝ := (D.exists_critical_root j).choose

theorem criticalRoot_mem (j : Fin N) :
    D.criticalRoot j∈Ioo (D.left j) (D.right j) :=
  (D.exists_critical_root j).choose_spec.1

theorem criticalRoot_eval (j : Fin N) : D.criticalPolynomial.eval (D.criticalRoot j)=0 :=
  (D.exists_critical_root j).choose_spec.2

theorem criticalRoot_strictMono : StrictMono D.criticalRoot := by
  intro i j hij
  exact (D.criticalRoot_mem i).2.trans ((D.separated i j hij).trans (D.criticalRoot_mem j).1)

#print axioms node_mem_Ioo_of_angle
#print axioms node_mem_Ioo_of_angle_not_special
#print axioms exists_gap_root_of_zero_period
#print axioms exists_critical_root
#print axioms criticalRoot_mem
#print axioms criticalRoot_eval
#print axioms criticalRoot_strictMono

end Cantor.InverseSpectral.Realization.FiniteGapData
