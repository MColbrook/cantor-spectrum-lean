module

public import Cantor.InverseSpectral.Realization.UniformReferenceHardy
public import Cantor.Operators.UniformGreenMoments
public import Cantor.Operators.UniformFundamentalBounds
import all Mathlib.Basic.Complex.Basic

/-! # Actual pure AC for uniform limits of the constructed finite-gap potentials

All reference moment and coefficient estimates are discharged from the
physical total-gap budget and actual uniform potential convergence.
Uniform convergence itself is an intermediate obligation: this theorem
does not assert construction of the corrected infinite-gap approximants.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Filter Metric Set MeasureTheory TauCeti
open FiniteGapData
open scoped BoundedContinuousFunction InnerProductSpace Topology

theorem pureAC_of_uniform_finiteTrace_limit {k : ℕ → ℕ}
    (D : ∀ n, FiniteGapData (k n)) {V : ℝ →ᵇ ℝ}
    (hlim : Tendsto (fun n => (D n).finiteTracePotential (physicalDirection (k n)))
      atTop (𝓝 V))
    (budget : ℝ) (hbudget : ∀ n, (∑j : Fin (k n),
      ((D n).right j-(D n).left j))≤budget) :
    Cantor.Operators.HasPurelyAbsolutelyContinuousSpectrum V := by
  apply Cantor.Operators.schrodinger_pureAC_of_continuous_compact_forcing ℝ
  intro f hf hfs fL hfae
  let W : ℕ → ℝ →ᵇ ℝ := fun n => (D n).finiteTracePotential (physicalDirection (k n))
  let G : ℕ → Fin 3 → ℂ → ℂ := fun n i =>
    if i=0 then (fun w => (D n).initialGreenValue (I*(1+w)/(1-w)))
    else if i=1 then (fun w => (D n).initialWeylValue (I*(1+w)/(1-w))) else (fun _ => 1)
  let a : ℕ → Fin 3 → ℂ → ℂ := fun n i z =>
    Cantor.Operators.compactGreenCoefficient f i (W n) z
  let C : Fin 3 → ℝ := fun i => if i=0 then 2 else
    if i=1 then 2*Real.exp (2*budget/3) else 1
  refine Cantor.Operators.spectralPVM_diag_ac_of_uniform_limit_Green_expansions
    ℝ (W := W) hlim fL G a ?_ C ?_ ?_ ?_
  · intro n i
    fin_cases i
    · simpa [G] using (D n).differentiableOn_initialGreenValue.comp_I_mul_one_add_div_one_sub
    · simpa [G] using (D n).differentiableOn_initialWeylValue.comp_I_mul_one_add_div_one_sub
    · simpa [G] using (differentiableOn_const (1 : ℂ) :
        DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (ball 0 1))
  · intro n i r hr0 hr1
    fin_cases i
    · simpa [G,C] using (D n).circleAverage_initialGreenValue_le_two hr0 hr1
    · simpa [G,C] using (D n).circleAverage_initialWeylValue_le_gap_budget
        budget (hbudget n) hr0 hr1
    · simp [G,C,Real.circleAverage_const]
  · intro R _
    exact Cantor.Operators.exists_uniform_compactGreenCoefficient_bound hlim hf hfs R
  · intro n z hz
    have hzpos : 0<z.im := hz
    have hzI : z+I≠0 := by
      intro heq
      have him := congrArg Complex.im heq
      simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at him
      linarith
    have hinv : I*(1+(z-I)/(z+I))/(1-(z-I)/(z+I))=z :=
      I_mul_one_add_sub_I_div_add_I_div_one_sub hzI
    simpa [G,a,W,Cantor.Operators.compactGreenCoefficient,Fin.sum_univ_succ,
      hinv,mul_comm,add_assoc] using
      (D n).finite_neg_inner_resolvent_expansion hz hf hfs fL hfae

#print axioms pureAC_of_uniform_finiteTrace_limit

end Cantor.InverseSpectral.Realization
