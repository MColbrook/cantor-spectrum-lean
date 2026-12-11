module

public import Cantor.InverseSpectral.Realization.SpectralNegativeNormalization
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Complex.SqrtDeriv

/-! # The genuine continuous closed-upper-half-plane spectral root

The explicit positive real/imaginary square-root formulas construct a
globally continuous folded root. On the closed upper half-plane it is the
canonical principal square root, and away from zero it is the actual
exponential spectral root. Its value at zero is genuinely zero. This
proves all upper-half-plane root limits, including negative boundary points.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane
open scoped Topology

def closedUpperSpectralRoot (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖+z.re)/2):ℂ)+(Real.sqrt ((‖z‖-z.re)/2):ℂ)*I

theorem continuous_closedUpperSpectralRoot : Continuous closedUpperSpectralRoot :=
  (Complex.continuous_ofReal.comp ((continuous_norm.add Complex.continuous_re).div_const 2).sqrt).add
    ((Complex.continuous_ofReal.comp ((continuous_norm.sub Complex.continuous_re).div_const 2).sqrt).mul continuous_const)

theorem closedUpperSpectralRoot_eq_sqrt {z : ℂ} (hz : 0≤z.im) :
    closedUpperSpectralRoot z=Complex.sqrt z := by
  apply Complex.ext
  · rw [Complex.sqrt,Complex.cpow_inv_two_re]
    simp [closedUpperSpectralRoot]
  · rw [Complex.sqrt,Complex.cpow_inv_two_im_eq_sqrt hz]
    simp [closedUpperSpectralRoot]

theorem sqrt_eq_spectralPrincipalRoot {z : ℂ} (hz : z≠0) :
    Complex.sqrt z=spectralPrincipalRoot z := by
  rw [Complex.sqrt,Complex.cpow_def_of_ne_zero hz,spectralPrincipalRoot]
  congr 1

theorem closedUpperSpectralRoot_eq_spectralPrincipalRoot {z : ℂ} (hz : 0≤z.im) (hz0 : z≠0) :
    closedUpperSpectralRoot z=spectralPrincipalRoot z :=
  (closedUpperSpectralRoot_eq_sqrt hz).trans (sqrt_eq_spectralPrincipalRoot hz0)

@[simp] theorem closedUpperSpectralRoot_zero : closedUpperSpectralRoot 0=0 := by
  simp [closedUpperSpectralRoot]

theorem closedUpperSpectralRoot_negative_square {y : ℝ} (hy : 0<y) :
    closedUpperSpectralRoot ((-(y^2):ℝ):ℂ)=(y:ℂ)*I := by
  have hz0 : ((-(y^2):ℝ):ℂ)≠0 := by
    exact_mod_cast (neg_ne_zero.mpr (pow_ne_zero 2 hy.ne'))
  rw [closedUpperSpectralRoot_eq_spectralPrincipalRoot (z:=((-(y^2):ℝ):ℂ))
    (by simp only [Complex.ofReal_im,le_refl]) hz0]
  exact spectralPrincipalRoot_negative_square hy

theorem tendsto_spectralPrincipalRoot_upper_boundary (z : ℂ) :
    Tendsto spectralPrincipalRoot (𝓝[upperHalfPlaneSet] z) (𝓝 (closedUpperSpectralRoot z)) := by
  apply (continuous_closedUpperSpectralRoot.tendsto z).mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact closedUpperSpectralRoot_eq_spectralPrincipalRoot hw.le
    (by intro heq;simpa [heq] using hw)

#print axioms continuous_closedUpperSpectralRoot
#print axioms closedUpperSpectralRoot_eq_sqrt
#print axioms sqrt_eq_spectralPrincipalRoot
#print axioms closedUpperSpectralRoot_eq_spectralPrincipalRoot
#print axioms closedUpperSpectralRoot_zero
#print axioms closedUpperSpectralRoot_negative_square
#print axioms tendsto_spectralPrincipalRoot_upper_boundary

end Cantor.InverseSpectral.Realization.Boundary
