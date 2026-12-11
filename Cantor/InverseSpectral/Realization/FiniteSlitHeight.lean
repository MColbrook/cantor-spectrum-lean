module

public import Cantor.InverseSpectral.Realization.FiniteGapFTC
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.ClosedEdge
import all Mathlib.Basic.Complex.Basic

/-! # Constructed strictly positive finite slit heights -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set TauCeti
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_positive_gap_height (j : Fin N) :
    ∃h : ℝ, 0<h ∧ D.quasimomentumBoundary (D.criticalRoot j)=
      D.quasimomentumBoundary (D.left j)+(h : ℂ)*I := by
  let B : ℝ → ℂ := schwarzChristoffelBoundary D.criticalPrevertex D.criticalExponent ⟨I,by simp⟩
  have ha : D.left j∈Icc (D.left j) (D.criticalRoot j) := ⟨le_rfl,(D.criticalRoot_mem j).1.le⟩
  have hc : D.criticalRoot j∈Icc (D.left j) (D.criticalRoot j) := ⟨(D.criticalRoot_mem j).1.le,le_rfl⟩
  have hinj := schwarzChristoffelBoundary_injOn_Icc D.criticalPrevertex D.criticalExponent
    ⟨I,by simp⟩ (fun u _ => D.criticalPrevertex_free_left j u)
    (D.criticalExponent_sum_gt (D.left j)) (D.criticalExponent_sum_gt (D.criticalRoot j))
  have hne : B (D.criticalRoot j)-B (D.left j)≠0 := by
    intro heq
    exact (D.criticalRoot_mem j).1.ne' (hinj hc ha (sub_eq_zero.mp heq))
  have hinc := schwarzChristoffelBoundary_sub_eq_norm_mul D.criticalPrevertex D.criticalExponent
    ⟨I,by simp⟩ (fun u _ => D.criticalPrevertex_free_left j u)
    (D.criticalExponent_sum_gt (D.left j)) (D.criticalExponent_sum_gt (D.criticalRoot j))
    hc ha (D.criticalRoot_mem j).1.le
  rw [D.criticalEdgeAngle_left j ⟨le_rfl,(D.criticalRoot_mem j).1⟩] at hinc
  have he : Complex.exp ((Real.pi/2 : ℝ)*I)=I := by rw [Complex.exp_mul_I];simp
  rw [he] at hinc
  refine ⟨‖B (D.criticalRoot j)-B (D.left j)‖/2,half_pos (norm_pos_iff.mpr hne),?_⟩
  change B (D.criticalRoot j)/2=B (D.left j)/2+
    ((‖B (D.criticalRoot j)-B (D.left j)‖/2 : ℝ) : ℂ)*I
  push_cast
  dsimp only [B] at hinc ⊢
  linear_combination hinc/2

def finiteSlitHeight (j : Fin N) : ℝ :=
  (D.quasimomentumBoundary (D.criticalRoot j)-D.quasimomentumBoundary (D.left j)).im

theorem finiteSlitHeight_pos (j : Fin N) : 0<D.finiteSlitHeight j := by
  obtain ⟨h,hh,heq⟩ := D.exists_positive_gap_height j
  simpa [finiteSlitHeight,heq,Complex.mul_im] using hh

theorem quasimomentumBoundary_critical (j : Fin N) :
    D.quasimomentumBoundary (D.criticalRoot j)=
      D.quasimomentumBoundary (D.left j)+(D.finiteSlitHeight j : ℂ)*I := by
  obtain ⟨h,_,heq⟩ := D.exists_positive_gap_height j
  have hh : D.finiteSlitHeight j=h := by simp [finiteSlitHeight,heq,Complex.mul_im]
  rw [hh]
  exact heq

theorem finiteQuasimomentumBoundary_critical (j : Fin N) :
    D.finiteQuasimomentumBoundary (D.criticalRoot j)=
      D.finiteQuasimomentumBoundary (D.left j)+(D.finiteSlitHeight j : ℂ)*I := by
  dsimp only [finiteQuasimomentumBoundary]
  rw [D.quasimomentumBoundary_critical]
  ring

#print axioms exists_positive_gap_height
#print axioms finiteSlitHeight_pos
#print axioms quasimomentumBoundary_critical
#print axioms finiteQuasimomentumBoundary_critical

end Cantor.InverseSpectral.Realization.FiniteGapData
