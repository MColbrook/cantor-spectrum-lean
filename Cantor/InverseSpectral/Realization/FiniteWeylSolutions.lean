module

public import Cantor.InverseSpectral.InterlacingPick
public import Cantor.Operators.WeylGreenClassical

/-! # Constructed actual square-integrable finite-gap Weyl solutions

The positive initial branch is proved from the original ordered endpoints.
The genuine Riccati ODE, compact-torus recurrence and actual flux estimates
then construct normalized right and left half-line L² Schrödinger solutions.
No existence, Pick-sign or integrability oracle occurs in this construction.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open MeasureTheory Set

variable {N : ℕ} (D : FiniteGapData N)

theorem initialWeylValue_im_pos {z : ℂ} (hz : 0<z.im) : 0<(D.initialWeylValue z).im :=
  positiveWeylRoot_im_pos (D.initialRational_im_pos hz)

def rightWeylCoefficient (z : ℂ) : ℝ → ℂ := D.weylCoefficient z (D.initialDiscriminant z)

def leftWeylCoefficient (z : ℂ) : ℝ → ℂ := D.weylCoefficient z (-D.initialDiscriminant z)

theorem rightWeylCoefficient_zero {z : ℂ} (hz : z.im≠0) :
    D.rightWeylCoefficient z 0=D.initialWeylValue z :=
  D.weylCoefficient_initialDiscriminant_zero hz

theorem leftWeylCoefficient_zero {z : ℂ} (hz : z.im≠0) :
    D.leftWeylCoefficient z 0 = -D.initialWeylValue z :=
  D.weylCoefficient_neg_initialDiscriminant_zero hz

theorem hasDerivAt_rightWeylCoefficient {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    HasDerivAt (D.rightWeylCoefficient z)
      ((D.finiteTracePotential (physicalDirection N) x : ℂ)-z-(D.rightWeylCoefficient z x)^2) x :=
  D.hasDerivAt_weylCoefficient hz (D.initialDiscriminant_sq hz) x

theorem hasDerivAt_leftWeylCoefficient {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    HasDerivAt (D.leftWeylCoefficient z)
      ((D.finiteTracePotential (physicalDirection N) x : ℂ)-z-(D.leftWeylCoefficient z x)^2) x :=
  D.hasDerivAt_weylCoefficient hz (by simpa only [neg_sq] using D.initialDiscriminant_sq hz) x

theorem rightWeylCoefficient_im_nonneg {z : ℂ} (hz : 0<z.im) (x : ℝ) :
    0≤(D.rightWeylCoefficient z x).im := by
  apply D.weylCoefficient_im_nonneg_of_initial hz (D.initialDiscriminant_sq hz.ne')
  rw [D.weylCoefficient_initialDiscriminant_zero hz.ne']
  exact (D.initialWeylValue_im_pos hz).le

theorem leftWeylCoefficient_im_nonpos {z : ℂ} (hz : 0<z.im) (x : ℝ) :
    (D.leftWeylCoefficient z x).im≤0 := by
  apply D.weylCoefficient_im_nonpos_of_initial hz
    (by simpa only [neg_sq] using D.initialDiscriminant_sq hz.ne')
  rw [D.weylCoefficient_neg_initialDiscriminant_zero hz.ne',Complex.neg_im]
  exact neg_nonpos.mpr (D.initialWeylValue_im_pos hz).le

def rightWeylSolution (z : ℂ) : ℝ → ℂ :=
  Cantor.Operators.riccatiWeylSolution (D.rightWeylCoefficient z)

def rightWeylDerivative (z : ℂ) : ℝ → ℂ :=
  Cantor.Operators.riccatiWeylDerivative (D.rightWeylCoefficient z)

def leftWeylSolution (z : ℂ) : ℝ → ℂ :=
  Cantor.Operators.riccatiWeylSolution (D.leftWeylCoefficient z)

def leftWeylDerivative (z : ℂ) : ℝ → ℂ :=
  Cantor.Operators.riccatiWeylDerivative (D.leftWeylCoefficient z)

theorem rightWeylSolution_zero (z : ℂ) : D.rightWeylSolution z 0=1 :=
  Cantor.Operators.riccatiWeylSolution_zero _

theorem leftWeylSolution_zero (z : ℂ) : D.leftWeylSolution z 0=1 :=
  Cantor.Operators.riccatiWeylSolution_zero _

theorem rightWeylSolution_ne_zero (z : ℂ) (x : ℝ) : D.rightWeylSolution z x≠0 :=
  Cantor.Operators.riccatiWeylSolution_ne_zero _ _

theorem leftWeylSolution_ne_zero (z : ℂ) (x : ℝ) : D.leftWeylSolution z x≠0 :=
  Cantor.Operators.riccatiWeylSolution_ne_zero _ _

theorem hasDerivAt_rightWeylSolution {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    HasDerivAt (D.rightWeylSolution z) (D.rightWeylDerivative z x) x :=
  Cantor.Operators.hasDerivAt_riccatiWeylSolution
    (continuous_iff_continuousAt.mpr (fun y => (D.hasDerivAt_rightWeylCoefficient hz y).continuousAt)) x

theorem hasDerivAt_leftWeylSolution {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    HasDerivAt (D.leftWeylSolution z) (D.leftWeylDerivative z x) x :=
  Cantor.Operators.hasDerivAt_riccatiWeylSolution
    (continuous_iff_continuousAt.mpr (fun y => (D.hasDerivAt_leftWeylCoefficient hz y).continuousAt)) x

theorem hasDerivAt_rightWeylDerivative {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    HasDerivAt (D.rightWeylDerivative z)
      (((D.finiteTracePotential (physicalDirection N) x : ℂ)-z)*D.rightWeylSolution z x) x :=
  Cantor.Operators.hasDerivAt_riccatiWeylDerivative (D.hasDerivAt_rightWeylCoefficient hz) x

theorem hasDerivAt_leftWeylDerivative {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    HasDerivAt (D.leftWeylDerivative z)
      (((D.finiteTracePotential (physicalDirection N) x : ℂ)-z)*D.leftWeylSolution z x) x :=
  Cantor.Operators.hasDerivAt_riccatiWeylDerivative (D.hasDerivAt_leftWeylCoefficient hz) x

theorem rightWeylSolution_memLp {z : ℂ} (hz : 0<z.im) :
    MemLp (D.rightWeylSolution z) 2 (volume.restrict (Ioi 0)) ∧
      (∫x in Ioi (0 : ℝ), ‖D.rightWeylSolution z x‖^2)≤(D.initialWeylValue z).im/z.im := by
  have h := Cantor.Operators.riccatiWeylSolution_memLp_right
    (D.hasDerivAt_rightWeylCoefficient hz.ne') hz (fun x _ => D.rightWeylCoefficient_im_nonneg hz x)
  simpa only [rightWeylSolution,D.rightWeylCoefficient_zero hz.ne'] using h

theorem leftWeylSolution_memLp {z : ℂ} (hz : 0<z.im) :
    MemLp (D.leftWeylSolution z) 2 (volume.restrict (Iic 0)) ∧
      (∫x in Iic (0 : ℝ), ‖D.leftWeylSolution z x‖^2)≤(D.initialWeylValue z).im/z.im := by
  have h := Cantor.Operators.riccatiWeylSolution_memLp_left
    (D.hasDerivAt_leftWeylCoefficient hz.ne') hz (fun x _ => D.leftWeylCoefficient_im_nonpos hz x)
  simpa only [leftWeylSolution,D.leftWeylCoefficient_zero hz.ne',Complex.neg_im,neg_neg] using h

theorem finiteWeylWronskian {z : ℂ} (hz : z.im≠0) :
    Cantor.Operators.weylWronskian (D.leftWeylSolution z) (D.leftWeylDerivative z)
      (D.rightWeylSolution z) (D.rightWeylDerivative z)=2*D.initialWeylValue z := by
  simp only [Cantor.Operators.weylWronskian,D.leftWeylSolution_zero,D.rightWeylSolution_zero,
    leftWeylDerivative,rightWeylDerivative,Cantor.Operators.riccatiWeylDerivative_zero,
    D.leftWeylCoefficient_zero hz,D.rightWeylCoefficient_zero hz,one_mul,mul_one]
  ring

theorem finiteWeylWronskian_ne_zero {z : ℂ} (hz : 0<z.im) :
    Cantor.Operators.weylWronskian (D.leftWeylSolution z) (D.leftWeylDerivative z)
      (D.rightWeylSolution z) (D.rightWeylDerivative z)≠0 := by
  rw [D.finiteWeylWronskian hz.ne']
  apply mul_ne_zero (by norm_num)
  intro h
  have hi := D.initialWeylValue_im_pos hz
  simpa [h] using hi

#print axioms initialWeylValue_im_pos
#print axioms rightWeylCoefficient_zero
#print axioms leftWeylCoefficient_zero
#print axioms hasDerivAt_rightWeylCoefficient
#print axioms hasDerivAt_leftWeylCoefficient
#print axioms rightWeylCoefficient_im_nonneg
#print axioms leftWeylCoefficient_im_nonpos
#print axioms rightWeylSolution_zero
#print axioms leftWeylSolution_zero
#print axioms rightWeylSolution_ne_zero
#print axioms leftWeylSolution_ne_zero
#print axioms hasDerivAt_rightWeylSolution
#print axioms hasDerivAt_leftWeylSolution
#print axioms hasDerivAt_rightWeylDerivative
#print axioms hasDerivAt_leftWeylDerivative
#print axioms rightWeylSolution_memLp
#print axioms leftWeylSolution_memLp
#print axioms finiteWeylWronskian
#print axioms finiteWeylWronskian_ne_zero

end Cantor.InverseSpectral.Realization.FiniteGapData
