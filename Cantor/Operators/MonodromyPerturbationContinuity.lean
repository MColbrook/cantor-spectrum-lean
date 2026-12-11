module

public import Cantor.ThinSpectrum.IDS.Flow

/-! The actual monodromy trace is jointly continuous in energy and in a
bounded-potential perturbation parameter. Canonical joint continuity of the
constructed Dyson flow proves this, rather than a continuity assumption. -/

@[expose] public noncomputable section

namespace Cantor.Operators

open TauCeti Cantor.ThinSpectrum Cantor.ThinSpectrum.IDS

theorem continuous_monodromy_trace_potential_energy {V W : ℝ → ℝ}
    (hV : Continuous V) (hW : Continuous W) (T : ℝ) :
    Continuous (fun q : ℝ × ℝ =>
      realFundamental (fun x => V x + q.1*W x) q.2 T 0 0 +
        realFundamental (fun x => V x + q.1*W x) q.2 T 1 1) := by
  let p : (ℝ × ℝ) → ℝ → PhaseSpace →L[ℝ] PhaseSpace :=
    fun q t => coefficient (fun x => V x + q.1*W x) q.2 t
  have hp : Continuous (Function.uncurry p) := by
    change Continuous (fun q : (ℝ × ℝ) × ℝ =>
      freeCoefficient + (V q.2 + q.1.1*W q.2 - q.1.2) • positionCoefficient)
    exact continuous_const.add (((hV.comp continuous_snd).add
      ((continuous_fst.comp continuous_fst).mul (hW.comp continuous_snd))).sub
        (continuous_snd.comp continuous_fst) |>.smul continuous_const)
  have hflow : Continuous (fun q : ℝ × ℝ =>
      firstOrderFlow (fun x => V x + q.1*W x) q.2 T) :=
    (continuous_parametric_dysonSeriesLeft hp).comp (continuous_id.prodMk continuous_const)
  have htrace : Continuous (fun q : ℝ × ℝ =>
      (firstOrderFlow (fun x => V x + q.1*W x) q.2 T (1,0)).1 +
        (firstOrderFlow (fun x => V x + q.1*W x) q.2 T (0,1)).2) :=
    ((hflow.clm_apply continuous_const).fst).add ((hflow.clm_apply continuous_const).snd)
  apply htrace.congr
  intro q
  have hVq : Continuous (fun x => V x + q.1*W x) := hV.add (continuous_const.mul hW)
  have h₁ := congrArg Prod.fst (firstOrderFlow_apply hVq q.2 T ((1 : ℝ),0))
  have h₂ := congrArg Prod.snd (firstOrderFlow_apply hVq q.2 T ((0 : ℝ),1))
  simp only [mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  exact congrArg₂ (fun a b : ℝ => a+b) h₁ h₂

theorem exists_trace_rectangle_above_neg_two {V W : ℝ → ℝ}
    (hV : Continuous V) (hW : Continuous W) (T energy : ℝ)
    (htr : realFundamental V energy T 0 0 + realFundamental V energy T 1 1 = 2) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ eps e : ℝ, |eps| < delta → |e-energy| < delta →
      -2 < realFundamental (fun x => V x + eps*W x) e T 0 0 +
        realFundamental (fun x => V x + eps*W x) e T 1 1 := by
  let D : ℝ × ℝ → ℝ := fun q =>
    realFundamental (fun x => V x + q.1*W x) q.2 T 0 0 +
      realFundamental (fun x => V x + q.1*W x) q.2 T 1 1
  have hD : Continuous D := continuous_monodromy_trace_potential_energy hV hW T
  have hzero : D (0, energy) = 2 := by simpa only [D, zero_mul, add_zero] using htr
  have hopen : IsOpen (D ⁻¹' Set.Ioi (-2)) := isOpen_Ioi.preimage hD
  have hmem : (0, energy) ∈ D ⁻¹' Set.Ioi (-2) := by
    change -2 < D (0, energy)
    rw [hzero]
    norm_num
  obtain ⟨delta, hdelta, hball⟩ := Metric.isOpen_iff.mp hopen (0, energy) hmem
  refine ⟨delta, hdelta, ?_⟩
  intro eps e heps he
  have hpoint : (eps, e) ∈ Metric.ball (0, energy) delta := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨heps, he⟩
  exact hball hpoint

end Cantor.Operators

#print axioms Cantor.Operators.continuous_monodromy_trace_potential_energy
#print axioms Cantor.Operators.exists_trace_rectangle_above_neg_two
