module

public import Cantor.InverseSpectral.FinitePickNormalization

/-! # The actual principal square root on the spectral half-plane -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Set UpperHalfPlane

def spectralPrincipalRoot (z : ℂ) : ℂ := Complex.exp (Complex.log z/2)

theorem spectralPrincipalRoot_sq {z : ℂ} (hz : z≠0) : (spectralPrincipalRoot z)^2=z := by
  rw [spectralPrincipalRoot,pow_two,← Complex.exp_add]
  convert Complex.exp_log hz using 1
  congr 1
  ring

theorem differentiableOn_spectralPrincipalRoot :
    DifferentiableOn ℂ spectralPrincipalRoot upperHalfPlaneSet := by
  intro z hz
  have hslit : z∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (show z.im≠0 from hz.ne'))
  exact (((hasDerivAt_id z).clog hslit).div_const 2).cexp.differentiableAt.differentiableWithinAt

theorem spectralPrincipalRoot_re_im_pos {z : ℂ} (hz : 0<z.im) :
    0<(spectralPrincipalRoot z).re ∧ 0<(spectralPrincipalRoot z).im := by
  have harg0 : 0<z.arg := by
    have hnonneg := Complex.arg_nonneg_iff.mpr hz.le
    have hne : z.arg≠0 := by
      intro heq
      exact hz.ne' (Complex.arg_eq_zero_iff.mp heq).2
    exact lt_of_le_of_ne hnonneg hne.symm
  have hargpi : z.arg<Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have hcos : 0<Real.cos (z.arg/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have hsin : 0<Real.sin (z.arg/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hre : (spectralPrincipalRoot z).re=Real.exp ((Complex.log z).re/2)*Real.cos (z.arg/2) := by
    norm_num [spectralPrincipalRoot,Complex.exp_re,Complex.div_re,Complex.div_im,Complex.log_im]
  have him : (spectralPrincipalRoot z).im=Real.exp ((Complex.log z).re/2)*Real.sin (z.arg/2) := by
    norm_num [spectralPrincipalRoot,Complex.exp_im,Complex.div_re,Complex.div_im,Complex.log_im]
  exact ⟨hre ▸ mul_pos (Real.exp_pos _) hcos,him ▸ mul_pos (Real.exp_pos _) hsin⟩

theorem finitePickLift_spectralPrincipalRoot {n : ℕ} (D : FiniteGapData n) {z : ℂ} (hz : 0<z.im) :
    D.finitePickLift (spectralPrincipalRoot z)=D.finiteQuasimomentum z := by
  have hz0 : z≠0 := by intro heq; simp [heq] at hz
  rw [D.finitePickLift_of_re_nonneg (spectralPrincipalRoot_re_im_pos hz).1.le,
    spectralPrincipalRoot_sq hz0,D.finiteQuasimomentumExtension_eq hz]

#print axioms spectralPrincipalRoot_sq
#print axioms differentiableOn_spectralPrincipalRoot
#print axioms spectralPrincipalRoot_re_im_pos
#print axioms finitePickLift_spectralPrincipalRoot

end Cantor.InverseSpectral.Realization
