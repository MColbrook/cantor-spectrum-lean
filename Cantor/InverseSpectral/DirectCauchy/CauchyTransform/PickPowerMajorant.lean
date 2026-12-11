module

public import TauCeti.Analysis.Complex.Sqrt
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # An explicit positive harmonic power majorant for a genuine Pick function

This majorant is constructed on the upper half-plane. Its statement does
not assert harmonic continuation across real gaps or a majorant on an
entire Denjoy domain. Principal square-root differentiation and harmonicity
are the canonical Mathlib and Tau Ceti theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex InnerProductSpace Set
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology

def pickRootMajorant (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  2*(Complex.sqrt (-I*F z)).re

theorem norm_rpow_half_le_rotated_sqrt (v : ℂ) (hv : 0≤v.im) :
    ‖v‖^(1/2:ℝ)≤2*(Complex.sqrt (-I*v)).re := by
  have hr : (-I*v).re=v.im := by simp
  have hn : ‖-I*v‖=‖v‖ := by simp
  rw [Complex.sqrt,Complex.cpow_inv_two_re,hr,hn,←Real.sqrt_eq_rpow]
  have hp : 0≤(‖v‖+v.im)/2 := by positivity
  nlinarith [Real.sq_sqrt (norm_nonneg v),Real.sq_sqrt hp,
    Real.sqrt_nonneg ‖v‖,Real.sqrt_nonneg ((‖v‖+v.im)/2)]

theorem harmonicOnNhd_pickRootMajorant {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hIm : ∀z∈upperHalfPlaneSet,0<(F z).im) :
    HarmonicOnNhd (pickRootMajorant F) upperHalfPlaneSet := by
  have hg : DifferentiableOn ℂ (fun z => Complex.sqrt (-I*F z)) upperHalfPlaneSet := by
    apply Complex.differentiableOn_sqrt.comp (hF.const_mul (-I))
    intro z hz
    exact Or.inl (by simpa using hIm z hz)
  have hr : HarmonicOnNhd (fun z => (Complex.sqrt (-I*F z)).re) upperHalfPlaneSet := by
    intro z hz
    exact (hg.analyticAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).harmonicAt_re
  have heq : pickRootMajorant F=(2:ℝ) • (fun z => (Complex.sqrt (-I*F z)).re) := by
    funext z
    rfl
  rw [heq]
  exact hr.const_smul

theorem pickRootMajorant_pos {F : ℂ → ℂ}
    (hIm : ∀z∈upperHalfPlaneSet,0<(F z).im) {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    0<pickRootMajorant F z := by
  have hs : -I*F z∈Complex.slitPlane := Or.inl (by simpa using hIm z hz)
  exact mul_pos (by norm_num) ((Complex.sqrt_re_pos_iff _).mpr hs)

theorem exists_actual_upper_pick_power_majorant {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hIm : ∀z∈upperHalfPlaneSet,0<(F z).im) :
    ∃U : ℂ → ℝ,HarmonicOnNhd U upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet,0<U z) ∧
      ∀z∈upperHalfPlaneSet,‖F z‖^(1/2:ℝ)≤U z :=
  ⟨pickRootMajorant F,harmonicOnNhd_pickRootMajorant hF hIm,
    fun z hz => pickRootMajorant_pos hIm hz,
    fun z hz => norm_rpow_half_le_rotated_sqrt (F z) (hIm z hz).le⟩

#print axioms norm_rpow_half_le_rotated_sqrt
#print axioms harmonicOnNhd_pickRootMajorant
#print axioms pickRootMajorant_pos
#print axioms exists_actual_upper_pick_power_majorant

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
