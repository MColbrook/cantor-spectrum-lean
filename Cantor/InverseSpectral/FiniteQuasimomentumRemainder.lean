module

public import Cantor.InverseSpectral.FiniteCriticalMoment
public import Cantor.InverseSpectral.PrimitiveInfinity

/-! # The finite physical quasimomentum has a finite square-root remainder

The exact first correction of its actual derivative gives integrable
power decay for the derivative of Theta minus the principal square root.
The attributed general primitive limit theorem then constructs a finite
limit through the whole upper half-plane, including tangential directions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem criticalDifferential_remainder_power_bound :
    ∃C : ℝ,0<C ∧ ∃R : ℝ,0<R ∧ ∀z∈upperHalfPlaneSet,R≤‖z‖ →
      ‖D.criticalDifferential z-z^((-1/2:ℝ):ℂ)/2‖≤C*‖z‖ ^(-3/2:ℝ) := by
  have hlim := D.tendsto_criticalDifferential_first_correction.norm
  have hev : ∀ᶠz : ℂ in cobounded ℂ⊓𝓟 upperHalfPlaneSet,
      ‖z*(2*D.criticalDifferential z/z^((-1/2:ℝ):ℂ)-1)‖≤|D.criticalFirstMoment|+1 := by
    have h := hlim.eventually (gt_mem_nhds (lt_add_one ‖-(D.criticalFirstMoment:ℂ)‖))
    exact h.mono (fun z hz=>by simpa only [norm_neg,norm_real,Real.norm_eq_abs] using hz.le)
  rw [eventually_inf_principal,Filter.hasBasis_cobounded_norm.eventually_iff] at hev
  obtain ⟨R0,_,hR0⟩ := hev
  let C := |D.criticalFirstMoment|+1
  let R := max R0 1
  refine ⟨C,by dsimp [C];positivity,R,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro z hz hzR
  have hz0 : z≠0 := by intro heq;simpa [heq] using hz
  have hp0 : z^((-1/2:ℝ):ℂ)≠0 :=
    fun h=>hz0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hpow : z^((-3/2:ℝ):ℂ)=z^((-1/2:ℝ):ℂ)/z := by
    have he : ((-3/2:ℝ):ℂ)=((-1/2:ℝ):ℂ)-1 := by norm_num
    rw [he,Complex.cpow_sub _ _ hz0,Complex.cpow_one]
  have heq : D.criticalDifferential z-z^((-1/2:ℝ):ℂ)/2=
      (z*(2*D.criticalDifferential z/z^((-1/2:ℝ):ℂ)-1))*z^((-3/2:ℝ):ℂ)/2 := by
    rw [hpow]
    field_simp [hz0,hp0]
  rw [heq,norm_div,norm_mul,Complex.norm_cpow_real]
  rw [show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  have hbound := hR0 ((le_max_left R0 1).trans hzR) hz
  change ‖z*(2*D.criticalDifferential z/z^((-1/2:ℝ):ℂ)-1)‖≤C at hbound
  have hnon := Real.rpow_nonneg (norm_nonneg z) (-3/2:ℝ)
  calc
    _ ≤ (C*‖z‖ ^(-3/2:ℝ))/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hnon) (by norm_num)
    _ ≤ C*‖z‖ ^(-3/2:ℝ) := by
      have hC : 0≤C := by dsimp [C];positivity
      nlinarith [mul_nonneg hC hnon]

theorem hasDerivAt_finiteQuasimomentum_sub_sqrt {z : ℂ} (hz : 0<z.im) :
    HasDerivAt (fun w : ℂ=>D.finiteQuasimomentum w-w^((1/2:ℝ):ℂ))
      (D.criticalDifferential z-z^((-1/2:ℝ):ℂ)/2) z := by
  have hslit : z∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
  have hpow := (Complex.hasStrictDerivAt_cpow_const (c:=((1/2:ℝ):ℂ)) hslit).hasDerivAt
  convert (D.hasDerivAt_finiteQuasimomentum hz).sub hpow using 1
  have he : ((1/2:ℝ):ℂ)-1=((-1/2:ℝ):ℂ) := by norm_num
  rw [he]
  push_cast
  ring

theorem exists_tendsto_finiteQuasimomentum_sub_sqrt :
    ∃C : ℂ,Tendsto (fun z : ℂ=>D.finiteQuasimomentum z-z^((1/2:ℝ):ℂ))
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 C) := by
  obtain ⟨C,hC,R,hR,hbound⟩ := D.criticalDifferential_remainder_power_bound
  exact Cantor.InverseSpectral.exists_tendsto_primitive_atInfinity_of_upperHalfPlane_power_bound
    (fun z hz=>D.hasDerivAt_finiteQuasimomentum_sub_sqrt hz) hC hR hbound (by norm_num)

#print axioms criticalDifferential_remainder_power_bound
#print axioms hasDerivAt_finiteQuasimomentum_sub_sqrt
#print axioms exists_tendsto_finiteQuasimomentum_sub_sqrt

end Cantor.InverseSpectral.Realization.FiniteGapData
