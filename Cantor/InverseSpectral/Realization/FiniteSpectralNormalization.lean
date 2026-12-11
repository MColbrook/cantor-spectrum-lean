module

public import Cantor.InverseSpectral.Realization.FiniteSC
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Infinity.Power
import all Mathlib.Basic.Complex.Basic

/-! # Exact zero and square-root normalization of the finite spectral map

The actual map is shifted by its constructed boundary value at zero.
Its leading coefficient at infinity is proved to be exactly one, through
the whole upper half-plane, from the genuine SC power asymptotic.
No assertion of the precise comb image is made before its proof.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Metric Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem sum_criticalExponent : (∑u : Option (Fin N × Fin 3), D.criticalExponent u)= -1/2 := by
  simp [Fintype.sum_option,Fintype.sum_prod_type,criticalExponent,Fin.sum_univ_succ]
  ring

def finiteQuasimomentum (z : ℂ) : ℂ :=
  D.quasimomentumPrimitive z-D.quasimomentumBoundary 0

def finiteQuasimomentumBoundary (x : ℝ) : ℂ :=
  D.quasimomentumBoundary x-D.quasimomentumBoundary 0

@[simp] theorem finiteQuasimomentumBoundary_zero : D.finiteQuasimomentumBoundary 0=0 := by
  simp [finiteQuasimomentumBoundary]

theorem tendsto_finiteQuasimomentum_boundary (x : ℝ) :
    Tendsto D.finiteQuasimomentum (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 (D.finiteQuasimomentumBoundary x)) :=
  (D.tendsto_quasimomentumPrimitive_boundary x).sub_const _

theorem hasDerivAt_finiteQuasimomentum {z : ℂ} (hz : 0<z.im) :
    HasDerivAt D.finiteQuasimomentum (D.criticalDifferential z) z :=
  (D.hasDerivAt_quasimomentumPrimitive hz).sub_const _

theorem finiteQuasimomentum_injOn : InjOn D.finiteQuasimomentum upperHalfPlaneSet := by
  intro z hz w hw heq
  exact D.quasimomentumPrimitive_injOn hz hw (sub_left_inj.mp heq)

theorem continuous_finiteQuasimomentumBoundary : Continuous D.finiteQuasimomentumBoundary :=
  D.continuous_quasimomentumBoundary.sub continuous_const

theorem tendsto_quasimomentumPrimitive_div_sqrt :
    Tendsto (fun z : ℂ => D.quasimomentumPrimitive z/z^((1/2 : ℝ) : ℂ))
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 1) := by
  have h := tendsto_schwarzChristoffelPrimitive_div_cpow_atInfinity_of_neg_one_lt_sum
    D.criticalPrevertex D.criticalExponent ⟨I,by simp⟩ (by rw [D.sum_criticalExponent];norm_num)
  rw [D.sum_criticalExponent] at h
  have htwo : ((-1/2 : ℝ)+1)=1/2 := by norm_num
  rw [htwo] at h
  have hhalf := h.div_const 2
  have hlim : Tendsto (fun z : ℂ =>
      (schwarzChristoffelPrimitive D.criticalPrevertex D.criticalExponent ⟨I,by simp⟩ z/
        z^((1/2 : ℝ) : ℂ))/2) (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 1) := by
    convert hhalf using 1 <;> norm_num
  apply hlim.congr'
  have hH : ∀ᶠz : ℂ in cobounded ℂ⊓𝓟 upperHalfPlaneSet, z∈upperHalfPlaneSet :=
    (Filter.eventually_mem_principal upperHalfPlaneSet).filter_mono inf_le_right
  filter_upwards [hH] with z hz
  rw [D.quasimomentumPrimitive_eq_SC hz]
  ring

theorem tendsto_inv_sqrt_cobounded :
    Tendsto (fun z : ℂ => (z^((1/2 : ℝ) : ℂ))⁻¹) (cobounded ℂ) (𝓝 0) := by
  have hpow : Tendsto (fun z : ℂ => z^((1/2 : ℝ) : ℂ)) (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_cpow_real,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/2)).comp tendsto_norm_cobounded_atTop
  exact tendsto_inv₀_cobounded.comp hpow

theorem tendsto_finiteQuasimomentum_div_sqrt :
    Tendsto (fun z : ℂ => D.finiteQuasimomentum z/z^((1/2 : ℝ) : ℂ))
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 1) := by
  have hc : Tendsto (fun z : ℂ => D.quasimomentumBoundary 0*(z^((1/2 : ℝ) : ℂ))⁻¹)
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_sqrt_cobounded.mono_left inf_le_left))
  have h := D.tendsto_quasimomentumPrimitive_div_sqrt.sub hc
  simpa only [finiteQuasimomentum,sub_div,div_eq_mul_inv,sub_mul,sub_zero] using h

#print axioms sum_criticalExponent
#print axioms finiteQuasimomentumBoundary_zero
#print axioms tendsto_finiteQuasimomentum_boundary
#print axioms hasDerivAt_finiteQuasimomentum
#print axioms finiteQuasimomentum_injOn
#print axioms continuous_finiteQuasimomentumBoundary
#print axioms tendsto_quasimomentumPrimitive_div_sqrt
#print axioms tendsto_inv_sqrt_cobounded
#print axioms tendsto_finiteQuasimomentum_div_sqrt

end Cantor.InverseSpectral.Realization.FiniteGapData
