module

public import Cantor.EuclideanTensor.DilationGraph
public import Cantor.EuclideanTensor.OperatorScaleAC

/-! The paper's exact positive-energy dilation in every Euclidean dimension. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators MeasureTheory
open scoped BoundedContinuousFunction Pointwise

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def energyDilatedPotential (L : ℝ) (V : E→ᵇℝ) : E→ᵇℝ :=
  L • Cantor.bcfDilate (Real.sqrt L) V

def energyDilationUnitary (L : ℝ) (hL : 0<L) : L2Space E≃ₗᵢ[ℂ]L2Space E :=
  dilationL2Equiv E (Real.sqrt L) (Real.sqrt_pos.mpr hL)

@[simp] theorem energyDilatedPotential_apply (L : ℝ) (V : E→ᵇℝ) (x : E) :
    energyDilatedPotential E L V x=L*V (Real.sqrt L • x) := rfl

theorem schrodinger_energy_dilation_conj (L : ℝ) (hL : 0<L) (V : E→ᵇℝ) :
    schrodinger (energyDilatedPotential E L V)=
      ((L:ℂ) • schrodinger V).conj
        ((energyDilationUnitary E L hL).toContinuousLinearEquiv : L2Space E≃ₗ[ℂ]L2Space E) := by
  simpa only [energyDilatedPotential,energyDilationUnitary,quadraticDilationPotential,
    ←Complex.ofReal_pow,Real.sq_sqrt hL.le] using
    schrodinger_quadraticDilation_conj E (Real.sqrt L) (Real.sqrt_pos.mpr hL) V

theorem schrodingerSpectrum_energy_dilation (L : ℝ) (hL : 0<L) (V : E→ᵇℝ) :
    schrodingerSpectrum (energyDilatedPotential E L V)=
      (fun t : ℝ=>L*t) '' schrodingerSpectrum V := by
  simp only [schrodingerSpectrum,realSpectrum_eq_canonical]
  rw [schrodinger_energy_dilation_conj E L hL V]
  rw [LinearPMap.realSpectrum_conj _ (energyDilationUnitary E L hL).toContinuousLinearEquiv]
  exact realSpectrum_real_scale (schrodinger V) hL.ne'

theorem norm_energyDilatedPotential (L : ℝ) (hL : 0<L) (V : E→ᵇℝ) :
    ‖energyDilatedPotential E L V‖=L*‖V‖ := Cantor.scaled_dilation_norm hL V

theorem bohrAlmostPeriodic_energyDilatedPotential (L : ℝ) (hL : 0<L) (V : E→ᵇℝ)
    (hV : Cantor.BohrAlmostPeriodic V) : Cantor.BohrAlmostPeriodic (energyDilatedPotential E L V) :=
  (hV.dilate (Real.sqrt_pos.mpr hL).ne').smul L

theorem schrodingerPureAC_energy_dilation (L : ℝ) (hL : 0<L) (V : E→ᵇℝ)
    (hV : SchrodingerPureAC V) : SchrodingerPureAC (energyDilatedPotential E L V) := by
  have hscale := operatorPureAC_real_scale (schrodinger V) (schrodinger_isSelfAdjoint E V) hL.ne' hV
  have hconj := operatorPureAC_conj ((L:ℂ) • schrodinger V)
    (selfAdjoint_real_scale (schrodinger V) (schrodinger_isSelfAdjoint E V) hL.ne')
    (energyDilationUnitary E L hL) hscale
  simpa only [SchrodingerPureAC,schrodinger_energy_dilation_conj E L hL V] using! hconj

#print axioms schrodinger_energy_dilation_conj
#print axioms schrodingerSpectrum_energy_dilation
#print axioms norm_energyDilatedPotential
#print axioms bohrAlmostPeriodic_energyDilatedPotential
#print axioms schrodingerPureAC_energy_dilation

end Cantor.EuclideanTensor
