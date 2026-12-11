module

public import Cantor.InverseSpectral.Realization.Boundary.QuadrantProperness
public import Cantor.InverseSpectral.Realization.Boundary.SpectralRealOrder
public import Cantor.InverseSpectral.Realization.Boundary.BoundaryGrowth

/-! # Closed-boundary order and properness of the genuine reflected lift

Continuity extends the actual strip inequalities to the real boundary.
The proved horizontal inequalities similarly pass to the boundary. The
physical boundary growth is carried by x² into the reflected lift, so the
rectangle criterion proves actual spectral properness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Bornology Complex Filter Set UpperHalfPlane
open scoped Topology

variable {A F : ℂ→ℂ}
  (hAc : ContinuousOn A {z : ℂ|0≤z.im})
  (haxis : ∀x : ℝ,x≤0 → (A (x:ℂ)).re=0)
  (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
  (heq : EqOn (closedPickExtension A) F upperHalfPlaneSet)

include hAc haxis heq

theorem closedPickExtension_strip {C : ℝ}
    (hstrip : ∀w∈upperHalfPlaneSet,w.im≤(F w).im ∧ (F w).im≤w.im+C)
    {z : ℂ} (hz : 0≤z.im) :
    z.im≤(closedPickExtension A z).im ∧ (closedPickExtension A z).im≤z.im+C := by
  have hGc : ContinuousOn (closedPickExtension A) (closure upperHalfPlaneSet) := by
    simpa only [upperHalfPlaneSet,Complex.closure_setOfPred_lt_im] using
      continuousOn_closedPickExtension hAc haxis
  have hzcl : z∈closure upperHalfPlaneSet := by
    simpa only [upperHalfPlaneSet,Complex.closure_setOfPred_lt_im,Set.mem_setOf_eq] using! hz
  have hi : ContinuousOn (fun z => (closedPickExtension A z).im)
      (closure upperHalfPlaneSet) := Complex.continuous_im.comp_continuousOn hGc
  constructor
  · apply le_on_closure (s:=upperHalfPlaneSet) _ Complex.continuous_im.continuousOn hi hzcl
    intro w hw
    rw [heq hw]
    exact (hstrip w hw).1
  · apply le_on_closure (s:=upperHalfPlaneSet) _ hi
      (Complex.continuous_im.add continuous_const).continuousOn hzcl
    intro w hw
    rw [heq hw]
    exact (hstrip w hw).2

theorem closedPickExtension_horizontal_monotone
    (hmono : ∀y : ℝ,0<y → Monotone (fun x : ℝ => (F ((x:ℂ)+(y:ℂ)*I)).re))
    {y : ℝ} (hy : 0≤y) :
    Monotone (fun x : ℝ => (closedPickExtension A ((x:ℂ)+(y:ℂ)*I)).re) := by
  have hg (y : ℝ) (hy : 0<y) :
      Monotone (fun x : ℝ => (closedPickExtension A ((x:ℂ)+(y:ℂ)*I)).re) := by
    intro a b hab
    have ha : 0<((a:ℂ)+(y:ℂ)*I).im := by simpa using hy
    have hb : 0<((b:ℂ)+(y:ℂ)*I).im := by simpa using hy
    change (closedPickExtension A ((a:ℂ)+(y:ℂ)*I)).re≤
      (closedPickExtension A ((b:ℂ)+(y:ℂ)*I)).re
    rw [heq ha,heq hb]
    exact hmono y hy hab
  rcases eq_or_lt_of_le hy with hy | hy
  · have hb : ∀x : ℝ,Tendsto (closedPickExtension A)
        (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (closedPickExtension A (x:ℂ))) := by
      intro x
      exact (continuousOn_closedPickExtension hAc haxis (x:ℂ) (by simp)).mono
        (by intro w hw; change 0≤w.im; exact hw.le)
    simpa only [←hy,Complex.ofReal_zero,zero_mul,add_zero] using
      monotone_spectral_real_boundary hg hb
  · exact hg y hy

theorem tendsto_closedPickExtension_real_atTop
    (hboundary : Tendsto (fun x : ℝ => (A (x:ℂ)).re) atTop atTop) :
    Tendsto (fun x : ℝ => (closedPickExtension A (x:ℂ)).re) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (hboundary.eventually_ge_atTop b)
  filter_upwards [eventually_ge_atTop (max R 1)] with x hx
  have hx1 : 1≤x := (le_max_right _ _).trans hx
  have hx0 : 0≤x := zero_le_one.trans hx1
  rw [closedPickExtension_of_re_nonneg A (by simpa using hx0)]
  have hsq : (x:ℂ)^2=((x^2:ℝ):ℂ) := by simp
  rw [hsq]
  exact hR _ (by nlinarith [le_max_left R 1])

include hFd

theorem spectral_properness_of_actual_pick_order {C : ℝ}
    (hpull : EqOn A (F ∘ spectralPrincipalRoot) upperHalfPlaneSet)
    (hstrip : ∀w∈upperHalfPlaneSet,w.im≤(F w).im ∧ (F w).im≤w.im+C)
    (hmono : ∀y : ℝ,0<y → Monotone (fun x : ℝ => (F ((x:ℂ)+(y:ℂ)*I)).re))
    (hboundary : Tendsto (fun x : ℝ => (A (x:ℂ)).re) atTop atTop) :
    Tendsto A (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (cobounded ℂ) := by
  have hGc := continuousOn_closedPickExtension hAc haxis
  have hGd : DifferentiableOn ℂ (closedPickExtension A) upperHalfPlaneSet :=
    hFd.congr heq
  apply tendsto_spectral_cobounded_of_pick_quadrant
    (F:=closedPickExtension A) _ (tendsto_pick_quadrant_cobounded hGc hGd
      (fun z hz => closedPickExtension_strip hAc haxis heq hstrip hz)
      (fun y hy => closedPickExtension_horizontal_monotone hAc haxis heq hmono hy)
      (tendsto_closedPickExtension_real_atTop hAc haxis heq hboundary))
  intro z hz
  change A z=closedPickExtension A (spectralPrincipalRoot z)
  rw [heq (spectralPrincipalRoot_re_im_pos hz).2]
  exact hpull hz

#print axioms closedPickExtension_strip
#print axioms closedPickExtension_horizontal_monotone
#print axioms tendsto_closedPickExtension_real_atTop
#print axioms spectral_properness_of_actual_pick_order

end Cantor.InverseSpectral.Realization.Boundary
