module

public import Cantor.InverseSpectral.Realization.FiniteEdgeAngles
public import Cantor.InverseSpectral.Realization.DivisorMotion
import all Mathlib.Basic.Complex.Basic

/-! # Actual derivatives of the two vertical finite gap edges -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set TauCeti UpperHalfPlane
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem hasDerivAt_quasimomentumBoundary_left (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.criticalRoot j)) :
    HasDerivAt D.quasimomentumBoundary
      ((schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent x : ℂ)*I/2) x := by
  have h := hasDerivAt_schwarzChristoffelBoundary D.criticalPrevertex D.criticalExponent
    ⟨I,by simp⟩ (fun u _ => D.criticalPrevertex_free_left j u) hx
  rw [D.criticalEdgeAngle_left j ⟨le_rfl,(D.criticalRoot_mem j).1⟩] at h
  have he : Complex.exp ((Real.pi/2 : ℝ)*I)=I := by rw [Complex.exp_mul_I];simp
  rw [he] at h
  exact h.div_const 2

theorem hasDerivAt_quasimomentumBoundary_right (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.criticalRoot j) (D.right j)) :
    HasDerivAt D.quasimomentumBoundary
      ((schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent x : ℂ)*(-I)/2) x := by
  have h := hasDerivAt_schwarzChristoffelBoundary D.criticalPrevertex D.criticalExponent
    ⟨I,by simp⟩ (fun u _ => D.criticalPrevertex_free_right j u) hx
  rw [D.criticalEdgeAngle_right j ⟨le_rfl,(D.criticalRoot_mem j).2⟩] at h
  have he : Complex.exp ((-Real.pi/2 : ℝ)*I)= -I := by
    rw [Complex.exp_mul_I]
    simp [neg_div]
  rw [he] at h
  exact h.div_const 2

theorem hasDerivAt_quasimomentumBoundary_node_left (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 Real.pi) (hnode : D.node j theta<D.criticalRoot j) :
    HasDerivAt (fun t => D.quasimomentumBoundary (D.node j t))
      (((schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent (D.node j theta) : ℂ)*I/2)*
        (((D.right j-D.left j)*Real.sin theta/2 : ℝ) : ℂ)) theta := by
  have h := (D.hasDerivAt_quasimomentumBoundary_left j
    ⟨(D.node_mem_Ioo_of_angle j htheta.1 htheta.2).1,hnode⟩).scomp theta
      (D.hasDerivAt_node j theta)
  simpa only [Function.comp_def,Complex.real_smul,mul_comm] using h

theorem hasDerivAt_quasimomentumBoundary_node_right (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 Real.pi) (hnode : D.criticalRoot j<D.node j theta) :
    HasDerivAt (fun t => D.quasimomentumBoundary (D.node j t))
      (((schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent (D.node j theta) : ℂ)*(-I)/2)*
        (((D.right j-D.left j)*Real.sin theta/2 : ℝ) : ℂ)) theta := by
  have h := (D.hasDerivAt_quasimomentumBoundary_right j
    ⟨hnode,(D.node_mem_Ioo_of_angle j htheta.1 htheta.2).2⟩).scomp theta
      (D.hasDerivAt_node j theta)
  simpa only [Function.comp_def,Complex.real_smul,mul_comm] using h

#print axioms hasDerivAt_quasimomentumBoundary_left
#print axioms hasDerivAt_quasimomentumBoundary_right
#print axioms hasDerivAt_quasimomentumBoundary_node_left
#print axioms hasDerivAt_quasimomentumBoundary_node_right

end Cantor.InverseSpectral.Realization.FiniteGapData
