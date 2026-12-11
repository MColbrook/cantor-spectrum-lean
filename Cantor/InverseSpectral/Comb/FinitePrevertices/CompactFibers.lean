module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.HorizontalOrder
public import Mathlib.Topology.Order.Compact

/-! # The genuine compact interval fibers of the slit positions

Derived boundary order, actual boundary surjectivity and properness give
a positive compact source interval for every finite slit position.
This checkpoint does not yet assert that its two endpoints are distinct
or identify its interior with a spectral gap.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem tendsto_re_real_boundary_atTop {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    Tendsto (fun x : ℝ => (F (x:ℂ)).re) atTop atTop := by
  have hcb : Tendsto (fun x : ℝ => (x:ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id)
  have harg : Tendsto (fun x : ℝ => (x:ℂ)) atTop
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
    apply tendsto_inf.mpr
    refine ⟨hcb,tendsto_principal.mpr (Eventually.of_forall ?_)⟩
    intro x
    change 0 ≤ (x:ℂ).im
    simp
  have hnorm := tendsto_norm_cobounded_atTop.comp (hFinf.comp harg)
  obtain ⟨R,hR,htail⟩ := D.exists_real_positive_boundary_tail hFc hFd hFU hF0 hFinf
  apply hnorm.congr'
  filter_upwards [eventually_ge_atTop R] with x hx
  have hxp : 0 < x := hR.trans_le hx
  have hre := (D.real_boundary_axes hFc hFd hFU hF0 hFinf).2 x hxp
  have hreal : F (x:ℂ) = ((F (x:ℂ)).re:ℂ) :=
    Complex.ext rfl (by simpa using htail x hx)
  change ‖F (x:ℂ)‖ = (F (x:ℂ)).re
  calc
    _ = ‖((F (x:ℂ)).re:ℂ)‖ := congrArg norm hreal
    _ = _ := by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hre]

theorem exists_slit_position_interval {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) (j : J) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ x : ℝ, (F (x:ℂ)).re = D.position j ↔ x ∈ Icc a b := by
  let r : ℝ → ℝ := fun x => (F (x:ℂ)).re
  let S : Set ℝ := {x | r x = D.position j}
  have hrc : Continuous r := Complex.continuous_re.comp (continuous_real_boundary hFc)
  have hrm : Monotone r := D.monotone_re_real_boundary hFc hFd hFU hFas
  have hSclosed : IsClosed S := isClosed_eq hrc continuous_const
  have hSne : S.Nonempty := by
    obtain ⟨x,hx⟩ := D.exists_real_boundary_preimage hFc hFU hFinf
      (w := (D.position j:ℂ)) (Or.inl (Or.inl ⟨(D.position_pos j).le,rfl⟩))
    exact ⟨x,by change (F (x:ℂ)).re = D.position j;simpa using congrArg Complex.re hx⟩
  have hSpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    by_contra hn
    have hre := (D.real_boundary_axes hFc hFd hFU hF0 hFinf).1 x (le_of_not_gt hn)
    exact (D.position_pos j).ne' (hx.symm.trans hre)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((D.tendsto_re_real_boundary_atTop hFc hFd hFU hF0 hFinf).eventually_gt_atTop (D.position j))
  have hSsub : S ⊆ Icc 0 R := by
    intro x hx
    refine ⟨(hSpos x hx).le,?_⟩
    by_contra hn
    exact (hR x (le_of_not_ge hn)).ne' (hx : r x = D.position j)
  have hScompact : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed hSsub
  obtain ⟨a,ha,hamin⟩ := hScompact.exists_isMinOn hSne continuous_id.continuousOn
  obtain ⟨b,hb,hbmax⟩ := hScompact.exists_isMaxOn hSne continuous_id.continuousOn
  refine ⟨a,b,hSpos a ha,hamin hb,fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨hamin hx,hbmax hx⟩
  · intro hx
    have hlow : D.position j ≤ r x := by rw [← ha];exact hrm hx.1
    have hhigh : r x ≤ D.position j := by rw [← hb];exact hrm hx.2
    exact le_antisymm hhigh hlow

#print axioms tendsto_re_real_boundary_atTop
#print axioms exists_slit_position_interval

end Cantor.InverseSpectral.Comb.Data
