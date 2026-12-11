module

public import Cantor.InverseSpectral.Realization.FiniteFundamental
public import Cantor.InverseSpectral.Realization.CompactKernelCoefficients
public import Cantor.Operators.WeylGreenMatrixElement

/-! # Exact three-term decomposition of the actual finite-gap Green kernel -/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

def finiteGreenKernel (z : ℂ) (x y : ℝ) : ℂ :=
  -(D.leftWeylSolution z (min x y)*D.rightWeylSolution z (max x y))/
    Cantor.Operators.weylWronskian (D.leftWeylSolution z) (D.leftWeylDerivative z)
      (D.rightWeylSolution z) (D.rightWeylDerivative z)

theorem finiteGreenKernel_eq_weylGreenKernel (z : ℂ) (x y : ℝ) :
    D.finiteGreenKernel z x y =
      Cantor.Operators.weylGreenKernel (D.leftWeylSolution z) (D.leftWeylDerivative z)
        (D.rightWeylSolution z) (D.rightWeylDerivative z) (x,y) := by
  unfold finiteGreenKernel Cantor.Operators.weylGreenKernel
  split_ifs with hyx
  · rw [min_eq_right hyx,max_eq_left hyx]
    ring
  · have hxy : x≤y := le_of_lt (lt_of_not_ge hyx)
    rw [min_eq_left hxy,max_eq_right hxy]
    ring

theorem finiteGreenKernel_decomposition {z : ℂ} (hz : 0<z.im) (x y : ℝ) :
    D.finiteGreenKernel z x y =
      D.initialGreenValue z*D.finiteCosine z x*D.finiteCosine z y+
      (D.initialWeylValue z/2)*D.finiteSine z x*D.finiteSine z y+
      ComplexFundamental.crossTerm (D.finiteTracePotential (physicalDirection N)) z x y := by
  by_cases hxy : x≤y
  · simp only [finiteGreenKernel,min_eq_left hxy,max_eq_right hxy,
      D.leftWeylSolution_eq_fundamental hz,D.rightWeylSolution_eq_fundamental hz,
      D.finiteWeylWronskian hz.ne',initialGreenValue,ComplexFundamental.crossTerm,
      finiteCosine,finiteSine,min_eq_left hxy,max_eq_right hxy]
    field_simp [D.initialWeylValue_ne_zero hz]
    ring
  · have hyx : y≤x := le_of_not_ge hxy
    simp only [finiteGreenKernel,min_eq_right hyx,max_eq_left hyx,
      D.leftWeylSolution_eq_fundamental hz,D.rightWeylSolution_eq_fundamental hz,
      D.finiteWeylWronskian hz.ne',initialGreenValue,ComplexFundamental.crossTerm,
      finiteCosine,finiteSine,min_eq_right hyx,max_eq_left hyx]
    field_simp [D.initialWeylValue_ne_zero hz]
    ring

theorem continuous_finiteGreenKernel {z : ℂ} (hz : 0<z.im) :
    Continuous (fun p : ℝ × ℝ => D.finiteGreenKernel z p.1 p.2) := by
  have hl : Continuous (D.leftWeylSolution z) :=
    continuous_iff_continuousAt.mpr (fun x => (D.hasDerivAt_leftWeylSolution hz.ne' x).continuousAt)
  have hr : Continuous (D.rightWeylSolution z) :=
    continuous_iff_continuousAt.mpr (fun x => (D.hasDerivAt_rightWeylSolution hz.ne' x).continuousAt)
  exact (((hl.comp (continuous_fst.min continuous_snd)).mul
    (hr.comp (continuous_fst.max continuous_snd))).neg).div_const _

#print axioms finiteGreenKernel_decomposition
#print axioms continuous_finiteGreenKernel
#print axioms finiteGreenKernel_eq_weylGreenKernel

end Cantor.InverseSpectral.Realization.FiniteGapData
