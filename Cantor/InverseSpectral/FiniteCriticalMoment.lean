module

public import Cantor.InverseSpectral.Realization.FiniteSpectralNormalization
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Infinity.Asymptotic

/-! # The exact first moment of the genuine finite critical differential

Its physical coefficient is a sum of critical-root displacements from the
gap midpoints. Its absolute value is bounded by half the total physical
gap length. The first differential correction at infinity is then a
canonical, kernel-checked Schwarz--Christoffel asymptotic.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def criticalFirstMoment : ℝ :=
  ∑j : Fin N, (D.criticalRoot j-(D.left j+D.right j)/2)

theorem abs_criticalFirstMoment_le :
    |D.criticalFirstMoment|≤(∑j : Fin N, (D.right j-D.left j))/2 := by
  unfold criticalFirstMoment
  calc
    _ ≤ ∑j : Fin N, |D.criticalRoot j-(D.left j+D.right j)/2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑j : Fin N, (D.right j-D.left j)/2 := by
      apply Finset.sum_le_sum
      intro j _
      exact abs_le.mpr ⟨by linarith [(D.criticalRoot_mem j).1],by linarith [(D.criticalRoot_mem j).2]⟩
    _ = _ := (Finset.sum_div _ _ _).symm

theorem sum_criticalPrevertex_moment :
    (∑u : Option (Fin N×Fin 3), (D.criticalExponent u:ℂ)*(D.criticalPrevertex u:ℂ))=
      (D.criticalFirstMoment:ℂ) := by
  simp only [Fintype.sum_option,Fintype.sum_prod_type,criticalExponent,criticalPrevertex]
  norm_num
  rw [criticalFirstMoment,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Fin.sum_univ_succ]
  ring

theorem tendsto_criticalDifferential_first_correction :
    Tendsto (fun z : ℂ => z*(2*D.criticalDifferential z/z^((-1/2:ℝ):ℂ)-1))
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 (-(D.criticalFirstMoment:ℂ))) := by
  have h := tendsto_mul_schwarzChristoffelIntegrand_div_cpow_sub_one_atInfinity
    D.criticalPrevertex D.criticalExponent
  rw [D.sum_criticalExponent,D.sum_criticalPrevertex_moment] at h
  apply h.congr'
  filter_upwards [mem_inf_of_right (mem_principal_self upperHalfPlaneSet)] with z hz
  rw [D.criticalSCIntegrand_eq_exp hz,criticalDifferential]
  ring

#print axioms abs_criticalFirstMoment_le
#print axioms sum_criticalPrevertex_moment
#print axioms tendsto_criticalDifferential_first_correction

end Cantor.InverseSpectral.Realization.FiniteGapData
