module

public import Cantor.InverseSpectral.Realization.Boundary.ImaginaryGrowth
public import Cantor.InverseSpectral.Comb.PickBoundaryMaximum

/-! # Derived unboundedness of the genuine positive spectral boundary

The actual physical-budget estimate forces unbounded interior real part
but zero linear coefficient. Applying the proved Pick boundary maximum
theorem to i*A rules out a bounded real boundary. The proved monotone real
boundary therefore tends to positive infinity. No boundary range or
properness conclusion is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane
open scoped Topology

variable {A F : ℂ→ℂ} (hAc : ContinuousOn A {z : ℂ|0≤z.im})
  (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
  (hpos : ∀z∈upperHalfPlaneSet,0<(A z).re)
  (hpull : EqOn A (F ∘ spectralPrincipalRoot) upperHalfPlaneSet)
  {G : ℝ} (hbound : ∀w∈upperHalfPlaneSet,‖F w-w‖≤G/(2*w.im))

include hAc hAd hpos hpull hbound

theorem not_bddAbove_spectral_real_boundary :
    ¬BddAbove (range (fun x : ℝ => (A (x:ℂ)).re)) := by
  rintro ⟨L,hL⟩
  have hrotc : ContinuousOn (fun z => I*A z) {z : ℂ|0≤z.im} := continuousOn_const.mul hAc
  have hrotd : DifferentiableOn ℂ (fun z => I*A z) upperHalfPlaneSet :=
    (differentiableOn_const I).mul hAd
  have hrotpos : ∀z∈upperHalfPlaneSet,0<(I*A z).im := by
    intro z hz
    simpa using hpos z hz
  have hrotbound : ∀x : ℝ,(I*A (x:ℂ)).im≤L := by
    intro x
    simpa using! hL (mem_range_self x)
  have hrotaxis : Tendsto (fun y : ℝ => (I*A ((y:ℂ)*I)).im/y) atTop (𝓝 0) := by
    simpa using! tendsto_re_imaginary_spectral_div_id_zero hpull hbound
  have hmax := Comb.pick_im_le_of_bounded_boundary_and_sublinear_axis hrotc hrotd hrotpos hrotbound hrotaxis
  obtain ⟨y,hy,hlarge⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_re_imaginary_spectral_atTop hpull hbound).eventually_gt_atTop L)).exists
  have hle : (A ((y:ℂ)*I)).re≤L := by
    simpa using hmax ((y:ℂ)*I) (by simpa using hy)
  exact not_lt_of_ge hle hlarge

theorem tendsto_spectral_real_boundary_atTop
    (hmono : Monotone (fun x : ℝ => (A (x:ℂ)).re)) :
    Tendsto (fun x : ℝ => (A (x:ℂ)).re) atTop atTop := by
  have hunbounded := not_bddAbove_spectral_real_boundary hAc hAd hpos hpull hbound
  apply Filter.tendsto_atTop.mpr
  intro b
  have hex : ∃x : ℝ,b≤(A (x:ℂ)).re := by
    by_contra hno
    apply hunbounded
    refine ⟨b,?_⟩
    rintro v ⟨x,rfl⟩
    exact (lt_of_not_ge ((not_exists.mp hno) x)).le
  obtain ⟨x,hx⟩ := hex
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hx.trans (hmono hy)

#print axioms not_bddAbove_spectral_real_boundary
#print axioms tendsto_spectral_real_boundary_atTop

end Cantor.InverseSpectral.Realization.Boundary
