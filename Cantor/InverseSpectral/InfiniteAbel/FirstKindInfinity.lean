module

public import Cantor.InverseSpectral.InfiniteAbel.FirstKindBoundary
public import Cantor.InverseSpectral.Realization.AbelianProductAsymptotic
public import Cantor.InverseSpectral.PrimitiveAsymptotic

/-! # Actual finite limits of the first-kind primitives at planar infinity

For `i<N` the differential decays as `z^(i-N-1/2)`, with exponent strictly
below -1. The checked affine-path primitive theorem gives a single limit
through the whole upper half-plane, including tangential approaches.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Asymptotics Bornology Complex Filter Set UpperHalfPlane
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem firstKindDifferential_isBigO (i : ℕ) :
    D.abelianDifferential i=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
      (fun z : ℂ=>z^(((i:ℝ)-(N:ℝ)-1/2:ℝ):ℂ)) := by
  have hp : (fun z : ℂ=>z^i)=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
      (fun z : ℂ=>z^((i:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_natCast,Complex.cpow_natCast] using
      (isBigO_refl (fun z : ℂ=>z^i) (cobounded ℂ⊓𝓟 upperHalfPlaneSet))
  have h := Cantor.InverseSpectral.mul_isBigO_cpow hp D.inverseCurveRoot_isBigO
  convert h using 1
  · rfl
  · ext z
    congr 1
    push_cast
    ring

theorem exists_tendsto_firstKindPrimitive_atInfinity (i : Fin N) :
    ∃v : ℂ,Tendsto (D.abelianPrimitive i.val)
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 v) := by
  apply Cantor.InverseSpectral.exists_tendsto_primitive_atInfinity_of_isBigO
    (fun z hz=>D.hasDerivAt_abelianPrimitive i.val hz) ?_ (D.firstKindDifferential_isBigO i.val)
  have hi : (i.val:ℝ)+1≤(N:ℝ) := by exact_mod_cast i.isLt
  linarith

#print axioms firstKindDifferential_isBigO
#print axioms exists_tendsto_firstKindPrimitive_atInfinity

end Cantor.InverseSpectral.Realization.FiniteGapData
