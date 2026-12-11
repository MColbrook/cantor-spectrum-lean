module

public import Cantor.InverseSpectral.Realization.Boundary.FiniteMartin
public import Cantor.InverseSpectral.Realization.Boundary.PickVerticalMonotonicity
public import Cantor.InverseSpectral.Realization.SpectralPrincipalRoot

/-! # Actual common finite Martin bounds and global subharmonicity

Vertical monotonicity and the exact physical gap budget prove a bound
uniform in every finite gap family, including at the spectral boundary.
Positivity and zero spectrum values prove global subharmonicity directly
from the canonical local sub-mean definition.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Set
open scoped ComplexConjugate

theorem norm_upperFold (z : ℂ) : ‖upperFold z‖=‖z‖ := by
  by_cases hz : 0≤z.im
  · rw [upperFold_of_im_nonneg hz]
  · rw [upperFold_of_im_nonpos (le_of_not_ge hz),Complex.norm_conj]

end Cantor.InverseSpectral.Realization.Boundary

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set UpperHalfPlane TauCeti InnerProductSpace MeasureTheory Metric
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem subharmonicOn_univ_finiteMartin : SubharmonicOn D.finiteMartin univ := by
  refine ⟨D.continuous_finiteMartin.continuousOn,fun z _ => ?_⟩
  by_cases hz : z∈realCarrier D.finiteBands
  · apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro r
    rw [D.finiteMartin_zero_on_spectrum hz]
    exact average_nonneg D.finiteMartin_nonneg
  · exact D.harmonicOnNhd_finiteMartin.subharmonicOn.frequently_le_setAverage z hz

theorem finiteMartin_le_uniform_upperHalfPlane {G : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) {z : ℂ} (hz : 0<z.im) :
    D.finiteMartin z≤Real.sqrt ‖z‖+1+G/2 := by
  have hroot := spectralPrincipalRoot_re_im_pos hz
  have hbound := D.finitePickLift_im_le_uniform hG hroot.1 hroot.2
  rw [finitePickLift_spectralPrincipalRoot D hz] at hbound
  have hz0 : z≠0 := by intro heq; simp [heq] at hz
  have hsq := congrArg norm (spectralPrincipalRoot_sq hz0)
  rw [norm_pow] at hsq
  have hnorm : ‖spectralPrincipalRoot z‖≤Real.sqrt ‖z‖ := by
    nlinarith [Real.sq_sqrt (norm_nonneg z),Real.sqrt_nonneg ‖z‖,norm_nonneg (spectralPrincipalRoot z)]
  have him : (spectralPrincipalRoot z).im≤Real.sqrt ‖z‖ :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnorm)
  rw [D.finiteMartin_eq_im hz.le,D.finiteQuasimomentumExtension_eq hz]
  linarith

theorem finiteMartin_le_uniform {G : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) (z : ℂ) :
    D.finiteMartin z≤Real.sqrt ‖z‖+1+G/2 := by
  let S : Set ℂ := {w | D.finiteMartin w≤Real.sqrt ‖w‖+1+G/2}
  have hS : IsClosed S := isClosed_le D.continuous_finiteMartin
    (((Real.continuous_sqrt.comp continuous_norm).add continuous_const).add continuous_const)
  have hinc : upperHalfPlaneSet⊆S := fun w hw => D.finiteMartin_le_uniform_upperHalfPlane hG hw
  have hcl : closure upperHalfPlaneSet⊆S := closure_minimal hinc hS
  have hmem : upperFold z∈closure upperHalfPlaneSet := by
    rw [Complex.closure_setOfPred_lt_im]
    exact upperFold_im_nonneg z
  have hvalue := hcl hmem
  change D.finiteMartin (upperFold z)≤Real.sqrt ‖upperFold z‖+1+G/2 at hvalue
  simpa only [finiteMartin,evenImaginaryExtension,upperFold_of_im_nonneg (upperFold_im_nonneg z),
    norm_upperFold] using hvalue

theorem finiteMartin_le_uniform_ball {G c R : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) {z : ℂ} (hz : ‖z-(c:ℂ)‖≤R) :
    D.finiteMartin z≤Real.sqrt (|c|+R)+1+G/2 := by
  have hnorm : ‖z‖≤|c|+R := by
    have htri := norm_add_le (z-(c:ℂ)) (c:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at htri
    linarith
  exact (D.finiteMartin_le_uniform hG z).trans (add_le_add
    (add_le_add (Real.sqrt_le_sqrt hnorm) le_rfl) le_rfl)

#print axioms Boundary.norm_upperFold
#print axioms subharmonicOn_univ_finiteMartin
#print axioms finiteMartin_le_uniform_upperHalfPlane
#print axioms finiteMartin_le_uniform
#print axioms finiteMartin_le_uniform_ball

end Cantor.InverseSpectral.Realization.FiniteGapData
