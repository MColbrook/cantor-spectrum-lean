module

public import Cantor.EuclideanTensor.ConstantShiftAC
public import Cantor.EuclideanTensor.DilationCorollaries

/-! The exact spectral, norm and AP/AC consequences of constant shifts. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators MeasureTheory
open scoped BoundedContinuousFunction

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem schrodingerSpectrum_sub_constant (V : E→ᵇℝ) (c : ℝ) :
    schrodingerSpectrum (V-BoundedContinuousFunction.const E c)=
      (fun x : ℝ=>x-c) '' schrodingerSpectrum V := by
  ext x
  rw [mem_schrodingerSpectrum_sub_constant_iff]
  constructor
  · intro hx
    exact ⟨x+c,hx,by ring⟩
  · rintro ⟨y,hy,rfl⟩
    simpa only [sub_add_cancel] using hy

theorem sub_neg_constant_eq_add (V : E→ᵇℝ) (c : ℝ) :
    V-BoundedContinuousFunction.const E (-c)=V+BoundedContinuousFunction.const E c := by
  ext x
  simp

theorem schrodingerSpectrum_add_constant (V : E→ᵇℝ) (c : ℝ) :
    schrodingerSpectrum (V+BoundedContinuousFunction.const E c)=
      (fun x : ℝ=>x+c) '' schrodingerSpectrum V := by
  rw [←sub_neg_constant_eq_add E V c,schrodingerSpectrum_sub_constant]
  simp only [sub_neg_eq_add]

theorem norm_add_constant_le (V : E→ᵇℝ) (c : ℝ) :
    ‖V+BoundedContinuousFunction.const E c‖ ≤ ‖V‖+|c| := by
  simpa only [BoundedContinuousFunction.norm_const_eq,Real.norm_eq_abs] using
    norm_add_le V (BoundedContinuousFunction.const E c)

theorem bohrAlmostPeriodic_add_constant (V : E→ᵇℝ) (c : ℝ)
    (hV : Cantor.BohrAlmostPeriodic V) : Cantor.BohrAlmostPeriodic (V+BoundedContinuousFunction.const E c) :=
  hV.add_const c

theorem schrodingerPureAC_add_constant (V : E→ᵇℝ) (c : ℝ) (hV : SchrodingerPureAC V) :
    SchrodingerPureAC (V+BoundedContinuousFunction.const E c) := by
  rw [←sub_neg_constant_eq_add E V c]
  exact schrodingerPureAC_sub_constant E V (-c) hV

theorem schrodingerSpectrum_dilation_add_constant (L : ℝ) (hL : 0<L) (V : E→ᵇℝ) (c : ℝ) :
    schrodingerSpectrum (energyDilatedPotential E L V+BoundedContinuousFunction.const E c)=
      (fun x : ℝ=>L*x+c) '' schrodingerSpectrum V := by
  rw [schrodingerSpectrum_add_constant,schrodingerSpectrum_energy_dilation E L hL V,Set.image_image]

#print axioms schrodingerSpectrum_add_constant
#print axioms norm_add_constant_le
#print axioms bohrAlmostPeriodic_add_constant
#print axioms schrodingerPureAC_add_constant
#print axioms schrodingerSpectrum_dilation_add_constant

end Cantor.EuclideanTensor
