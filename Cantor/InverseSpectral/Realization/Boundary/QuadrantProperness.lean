module

public import Cantor.InverseSpectral.Comb.RectangleOrder
public import Cantor.InverseSpectral.Realization.Boundary.ClosedPickExtension
public import Cantor.Operators.SquareRootAsymptotic

/-! # Properness from the actual Pick strip and horizontal order

The root-authored, independently reviewable rectangle-integral theorem
bounds the real part from its boundary value. A large imaginary coordinate
is controlled directly by the lower Pick strip bound; a bounded imaginary
coordinate and a large real coordinate are controlled by that rectangle
bound. This proves properness in the first quadrant without assuming a
tangential square-root asymptotic.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Bornology Complex Filter Set UpperHalfPlane
open scoped Topology

theorem tendsto_pick_quadrant_cobounded {F : ℂ→ℂ} {C : ℝ}
    (hFc : ContinuousOn F {z : ℂ|0≤z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hstrip : ∀z : ℂ,0≤z.im → z.im≤(F z).im ∧ (F z).im≤z.im+C)
    (hmono : ∀y : ℝ,0≤y → Monotone (fun x : ℝ => (F ((x:ℂ)+(y:ℂ)*I)).re))
    (hboundary : Tendsto (fun x : ℝ => (F (x:ℂ)).re) atTop atTop) :
    Tendsto F (cobounded ℂ⊓𝓟 {z : ℂ|0<z.re ∧ 0<z.im}) (cobounded ℂ) := by
  rw [←tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro b
  let B : ℝ := max b 1
  have hB : 0<B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨R,hR⟩ := (Filter.eventually_atTop.mp
    (hboundary.eventually_ge_atTop (B+|C| *B)))
  have hev : ∀ᶠz : ℂ in cobounded ℂ⊓𝓟 {z : ℂ|0<z.re ∧ 0<z.im},
      max (R+1) 0+B≤‖z‖ :=
    (tendsto_norm_cobounded_atTop.mono_left inf_le_left).eventually_ge_atTop _
  filter_upwards [hev,Filter.mem_inf_of_right (show {z : ℂ|0<z.re ∧ 0<z.im}∈
    𝓟 {z : ℂ|0<z.re ∧ 0<z.im} from Filter.mem_principal_self _)] with z hz hQ
  apply (le_max_left b 1).trans
  by_cases him : B≤z.im
  · exact him.trans ((hstrip z hQ.2.le).1.trans
      ((le_abs_self (F z).im).trans (Complex.abs_im_le_norm _)))
  · have himB : z.im<B := lt_of_not_ge him
    have hnorm : ‖z‖≤z.re+z.im := by
      simpa only [abs_of_pos hQ.1,abs_of_pos hQ.2] using Complex.norm_le_abs_re_add_abs_im z
    have hx : R≤z.re-1 := by linarith [le_max_left (R+1) 0]
    have hb := hR (z.re-1) hx
    have hrect := Comb.real_lower_bound_from_boundary hFc hFd hstrip hmono z.re hQ.2.le
    have heq : (z.re:ℂ)+(z.im:ℂ)*I=z := Complex.re_add_im z
    rw [heq] at hrect
    have hprod : C*z.im≤|C| *B :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hQ.2.le).trans
        (mul_le_mul_of_nonneg_left himB.le (abs_nonneg C))
    exact (show B≤(F z).re by linarith).trans
      ((le_abs_self (F z).re).trans (Complex.abs_re_le_norm _))

theorem tendsto_spectral_cobounded_of_pick_quadrant {A F : ℂ→ℂ}
    (hpull : EqOn A (F ∘ spectralPrincipalRoot) upperHalfPlaneSet)
    (hproper : Tendsto F (cobounded ℂ⊓𝓟 {z : ℂ|0<z.re ∧ 0<z.im}) (cobounded ℂ)) :
    Tendsto A (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (cobounded ℂ) := by
  have hroot : Tendsto spectralPrincipalRoot (cobounded ℂ⊓𝓟 upperHalfPlaneSet)
      (cobounded ℂ⊓𝓟 {z : ℂ|0<z.re ∧ 0<z.im}) := by
    apply tendsto_inf.mpr
    constructor
    · have hp := Cantor.Operators.tendsto_principal_sqrt_cobounded.mono_left
        (show cobounded ℂ⊓𝓟 upperHalfPlaneSet≤cobounded ℂ from inf_le_left)
      apply hp.congr'
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self upperHalfPlaneSet)] with z hz
      have hz0 : z≠0 := by intro heq;simpa [heq] using hz
      rw [spectralPrincipalRoot,Complex.cpow_def_of_ne_zero hz0]
      congr 1
      push_cast
      ring
    · apply tendsto_principal.mpr
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self upperHalfPlaneSet)] with z hz
      exact spectralPrincipalRoot_re_im_pos hz
  exact (hproper.comp hroot).congr' (by
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self upperHalfPlaneSet)] with z hz
    exact (hpull hz).symm)

#print axioms tendsto_pick_quadrant_cobounded
#print axioms tendsto_spectral_cobounded_of_pick_quadrant

end Cantor.InverseSpectral.Realization.Boundary
