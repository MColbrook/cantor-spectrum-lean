module

public import Cantor.InverseSpectral.Comb.InverseCharts
import all TauCeti.Analysis.Complex.Conformal.ExtremalFamily

/-! # Constructed nonconstant normal limits of actual inverse charts

For decreasing conformal domains sharing an interior ball, the inverse maps,
expressed in the first domain's disc chart, have a nonconstant injective
holomorphic subsequential limit. Hurwitz's omitted-value theorem puts the
actual inverse-chart limit inside every domain, including the omitted slits.
This does not replace the spectral normalization or the uniform-in-space
almost-periodic approximation required later.

Reuse: canonical Tau Ceti Montel and Hurwitz, and the proved internal
pointed-injection closedness lemma of ExtremalFamily.lean, Apache-2.0,
Tau Ceti contributors, commit 2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Filter TauCeti
open scoped Topology

variable {U : ℕ→Set ℂ} {f : ℕ→ℂ→ℂ} {z0 : ℂ}

theorem exists_pointed_inverse_limit (hU : ∀ n, IsOpen (U n))
    (hsub : ∀ n, U n⊆U 0) (hf : ∀ n, IsNormalizedRiemannMapOn (f n) (U n) z0)
    {r : ℝ} (hr : 0<r) (hball : ∀ n, closedBall z0 r⊆U n) :
    ∃ (φ : ℕ→ℕ) (H : ℂ→ℂ), StrictMono φ ∧
      IsPointedDiscInjectionOn H (ball 0 1) 0 ∧
      TendstoLocallyUniformlyOn (fun n => inverseDiscChart U f (φ n)) H atTop (ball 0 1) := by
  have hp := inverseDiscChart_pointed hU hsub hf
  have hb : IsLocallyBoundedOn (inverseDiscChart U f) (ball 0 1) :=
    isLocallyBoundedOn_of_forall_norm_le (fun n z hz => (hp n).norm_le_one hz)
  obtain ⟨φ,H,hφ,hH,hconv⟩ := montel isOpen_ball (fun n => (hp n).differentiableOn) hb
  have hzero : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hdconv := hconv.deriv (Eventually.of_forall (fun n => (hp (φ n)).differentiableOn))
    isOpen_ball
  have hlow : r*‖deriv (f 0) z0‖≤‖deriv H 0‖ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hdconv.tendsto_at hzero).norm
      (Eventually.of_forall (fun n => inverseDiscChart_deriv_lower hU hf hr hball (φ n)))
  have hpos : 0<‖deriv H 0‖ := lt_of_lt_of_le
    (mul_pos hr (norm_pos_iff.mpr (hf 0).deriv_ne_zero_base)) hlow
  refine ⟨φ,H,hφ,?_,hconv⟩
  exact TauCeti.isPointedDiscInjectionOn_of_tendstoLocallyUniformlyOn isOpen_ball
    (convex_ball (0:ℂ) 1).isPreconnected hzero (Eventually.of_forall (fun n => hp (φ n)))
    hconv (norm_pos_iff.mp hpos)

theorem inverse_limit_mapsTo_intersection (hU : ∀ n, IsOpen (U n))
    (hanti : Antitone U) (hf : ∀ n, IsNormalizedRiemannMapOn (f n) (U n) z0)
    {φ : ℕ→ℕ} (hφ : StrictMono φ) {H : ℂ→ℂ}
    (hH : IsPointedDiscInjectionOn H (ball 0 1) 0)
    (hconv : TendstoLocallyUniformlyOn (fun n => inverseDiscChart U f (φ n)) H atTop
      (ball 0 1)) :
    MapsTo (inverseChart (U 0) (f 0) ∘ H) (ball 0 1) (⋂ n, U n) := by
  have hsub : ∀ n, U n⊆U 0 := fun n => hanti (Nat.zero_le n)
  have hp := inverseDiscChart_pointed hU hsub hf
  have hnc : ∀ v : ℂ, ¬∀ z∈ball (0:ℂ) 1, H z=v := by
    intro v hv
    have hd := TauCeti.deriv_eq_zero_of_forall_eq isOpen_ball
      (mem_ball_self (show (0:ℝ)<1 by norm_num)) hv
    exact hH.deriv_ne_zero isOpen_ball (mem_ball_self one_pos) hd
  intro z hz
  let x := inverseChart (U 0) (f 0) (H z)
  have hx0 : x∈U 0 := inverseChart_mapsTo (hf 0) (hH.mapsTo hz)
  have hfx : f 0 x=H z := (hf 0).surjOn.rightInvOn_invFunOn (hH.mapsTo hz)
  change x∈⋂ n, U n
  refine mem_iInter.mpr (fun N => ?_)
  by_contra hxN
  have havoids : ∀ᶠ n in atTop, ∀ w∈ball (0:ℂ) 1,
      inverseDiscChart U f (φ n) w≠f 0 x := by
    filter_upwards [eventually_ge_atTop N] with n hn w hw heq
    have hxn : inverseChart (U (φ n)) (f (φ n)) w∈U (φ n) :=
      inverseChart_mapsTo (hf (φ n)) hw
    have hNx : N≤φ n := hn.trans (hφ.id_le n)
    have he : inverseChart (U (φ n)) (f (φ n)) w=x :=
      (hf 0).injOn (hsub (φ n) hxn) hx0 heq
    exact hxN (he ▸ hanti hNx hxn)
  have havoid := TauCeti.hurwitz_forall_ne isOpen_ball
    (convex_ball (0:ℂ) 1).isPreconnected
    (Eventually.of_forall (fun n => (hp (φ n)).differentiableOn)) hconv
    havoids.frequently (hnc (f 0 x))
  exact havoid z hz hfx.symm

#print axioms exists_pointed_inverse_limit
#print axioms inverse_limit_mapsTo_intersection

end Cantor.InverseSpectral.Comb
