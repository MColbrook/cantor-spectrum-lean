module

public import Cantor.InverseSpectral.Realization.Boundary.FiniteMartin

/-! # The literal finite spectral map continued through an open gap

The genuine vertical Schwarz reflection about the actual finite slit
base is holomorphic throughout the full open gap strip. Its imaginary
part is exactly the already constructed finite Martin function. This
retains the actual real normalization, rather than choosing an unrelated
harmonic conjugate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

variable {N : ℕ} (D : FiniteGapData N)

def finiteGapContinuation (j : Fin N) : ℂ→ℂ :=
  lineSchwarzReflection 0 1 (D.finiteSlitBase j:ℂ) I D.finiteQuasimomentumExtension

theorem differentiableOn_finiteGapContinuation (j : Fin N) :
    DifferentiableOn ℂ (D.finiteGapContinuation j)
      {z : ℂ | z.re∈Ioo (D.left j) (D.right j)} := by
  let U : Set ℂ := {z : ℂ | z.re∈Ioo (D.left j) (D.right j)}
  have hU : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  apply differentiableOn_lineSchwarzReflection_of_symmetric hU
  · intro z hz
    simp only [sub_zero,div_one,zero_add,one_mul]
    change (conj z).re∈Ioo (D.left j) (D.right j)
    change z.re∈Ioo (D.left j) (D.right j) at hz
    simpa only [Complex.conj_re] using hz
  · exact D.continuousOn_finiteQuasimomentumExtension.mono
      (fun z hz => by simpa only [sub_zero,div_one,mem_ofPred_eq] using hz.2)
  · intro z hz
    have hzh : 0<z.im := by simpa only [sub_zero,div_one,mem_ofPred_eq] using hz.2
    exact (D.hasDerivAt_finiteQuasimomentumExtension hzh).differentiableAt.differentiableWithinAt
  · intro z hz hzim
    have him : z.im=0 := by simpa only [sub_zero,div_one] using hzim
    have hzreal : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [him])
    have hre : (D.finiteQuasimomentumExtension z).re=D.finiteSlitBase j := by
      rw [hzreal,D.finiteQuasimomentumExtension_ofReal]
      exact (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hz)).1
    norm_num [Complex.div_im,Complex.sub_re,hre]

theorem finiteGapContinuation_im (j : Fin N) (z : ℂ) :
    (D.finiteGapContinuation j z).im=D.finiteMartin z :=
  lineSchwarzReflection_im_eq_even D.finiteQuasimomentumExtension (D.finiteSlitBase j) z

theorem finiteGapContinuation_upper (j : Fin N) {z : ℂ} (hz : 0<z.im) :
    D.finiteGapContinuation j z=D.finiteQuasimomentum z := by
  rw [finiteGapContinuation,lineSchwarzReflection_of_coord_im_nonneg
    D.finiteQuasimomentumExtension (by simp) (by simp)
      (by simpa only [sub_zero,div_one] using hz.le)]
  exact D.finiteQuasimomentumExtension_eq hz

theorem finiteGapContinuation_real_re (j : Fin N) {x : ℝ}
    (hx : x∈Icc (D.left j) (D.right j)) :
    (D.finiteGapContinuation j (x:ℂ)).re=D.finiteSlitBase j := by
  rw [finiteGapContinuation,lineSchwarzReflection_of_coord_im_nonneg
    D.finiteQuasimomentumExtension (by simp) (by simp) (by simp),
    D.finiteQuasimomentumExtension_ofReal]
  exact (D.finiteBoundary_mem_slit j hx).1

#print axioms differentiableOn_finiteGapContinuation
#print axioms finiteGapContinuation_im
#print axioms finiteGapContinuation_upper
#print axioms finiteGapContinuation_real_re

end Cantor.InverseSpectral.Realization.FiniteGapData
