module

public import Cantor.InverseSpectral.Realization.FiniteMatrixElement
public import Cantor.Operators.ScalarResolventDisk
public import Cantor.Operators.SpectralACDensity
public import Mathlib.Tactic.FinCases
import all Mathlib.Basic.Complex.Basic

/-! # Pure absolute continuity of the actual constructed finite-gap operator

The actual scalar resolvent is expanded in the two constructed Hardy
references and a constant function, with proved continuous coefficients.
The canonical PVM theorem gives absolute continuity on compact forcing.
Genuine L² density then gives absolute continuity of every actual diagonal
spectral measure, which is the operator definition of pure AC.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Metric Set MeasureTheory TauCeti
open scoped BoundedContinuousFunction InnerProductSpace

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteTracePotential_hasPurelyAbsolutelyContinuousSpectrum :
    Cantor.Operators.HasPurelyAbsolutelyContinuousSpectrum
      (D.finiteTracePotential (physicalDirection N)) := by
  apply Cantor.Operators.schrodinger_pureAC_of_continuous_compact_forcing ℝ
  intro f hf hfs fL hfae
  let V : ℝ →ᵇ ℝ := D.finiteTracePotential (physicalDirection N)
  obtain ⟨Cg,hCg,hg⟩ := D.circleAverage_initialGreenValue_bound
  obtain ⟨Cm,hCm,hm⟩ := D.circleAverage_initialWeylValue_bound
  let G : Fin 3 → ℂ → ℂ := fun i =>
    if i=0 then (fun w => D.initialGreenValue (I*(1+w)/(1-w)))
    else if i=1 then (fun w => D.initialWeylValue (I*(1+w)/(1-w))) else (fun _ => 1)
  let a : Fin 3 → ℂ → ℂ := fun i =>
    if i=0 then ComplexFundamental.cosineCoefficient V f
    else if i=1 then ComplexFundamental.sineCoefficient V f
    else ComplexFundamental.crossCoefficient V f
  let C : Fin 3 → ℝ := fun i => if i=0 then Cg else if i=1 then Cm else 1
  change (((Cantor.Operators.schrodinger V).spectralPVM
    (Cantor.Operators.schrodinger_isSelfAdjoint ℝ V)).diag fL)≪(volume : Measure ℝ)
  refine Cantor.Operators.spectralPVM_diag_ac_of_upperHalfPlane_decomposition
    (Cantor.Operators.schrodinger V) (Cantor.Operators.schrodinger_isSelfAdjoint ℝ V)
    fL G a ?_ ?_ C ?_ ?_
  · intro i
    fin_cases i
    · simpa [G] using D.differentiableOn_initialGreenValue.comp_I_mul_one_add_div_one_sub
    · simpa [G] using D.differentiableOn_initialWeylValue.comp_I_mul_one_add_div_one_sub
    · simpa [G] using (differentiableOn_const (1 : ℂ) :
        DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (ball 0 1))
  · intro i
    fin_cases i
    · simpa [a] using ComplexFundamental.continuous_cosineCoefficient (V := V) V.continuous hf hfs
    · simpa [a] using ComplexFundamental.continuous_sineCoefficient (V := V) V.continuous hf hfs
    · simpa [a] using ComplexFundamental.continuous_crossCoefficient (V := V) V.continuous hf hfs
  · intro i r hr0 hr1
    fin_cases i
    · simpa [G,C] using hg r hr0 hr1
    · simpa [G,C] using hm r hr0 hr1
    · simp [G,C,Real.circleAverage_const]
  · intro z hz
    have hzpos : 0<z.im := hz
    have hzI : z+I≠0 := by
      intro heq
      have him := congrArg Complex.im heq
      simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at him
      linarith [hzpos]
    have hinv : I*(1+(z-I)/(z+I))/(1-(z-I)/(z+I))=z :=
      I_mul_one_add_sub_I_div_add_I_div_one_sub hzI
    simpa [G,a,V,Fin.sum_univ_succ,hinv,mul_comm,add_assoc] using
      D.finite_neg_inner_resolvent_expansion hz hf hfs fL hfae

#print axioms finiteTracePotential_hasPurelyAbsolutelyContinuousSpectrum

end Cantor.InverseSpectral.Realization.FiniteGapData
