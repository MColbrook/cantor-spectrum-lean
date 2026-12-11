module

public import Cantor.InverseSpectral.Comb.NormalizedUniqueness

/-! # Uniqueness from the manuscript's negative spectral-ray normalization

Two genuine zero/infinity maps onto the same comb differ by a positive
source dilation. Continuity extends that equality to the negative real
axis, where the actual normalization at `-y²` fixes the dilation. This
uses precisely the negative-ray normalization of Gesztesy--Yuditskii
(2006), equation (2.58); no uniform angular asymptotic is required.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem negative_normalized_maps_eqOn {F G : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    (hGc : ContinuousOn G {z | 0 ≤ z.im})
    (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGU : BijOn G upperHalfPlaneSet D.domain) (hG0 : G 0 = 0)
    (hGinf : Tendsto G (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    (hFas : Tendsto (fun y : ℝ => F ((-(y^2):ℝ):ℂ)/((y:ℂ)*I)) atTop (𝓝 1))
    (hGas : Tendsto (fun y : ℝ => G ((-(y^2):ℝ):ℂ)/((y:ℂ)*I)) atTop (𝓝 1)) :
    EqOn F G upperHalfPlaneSet := by
  obtain ⟨a,ha,hEq⟩ := D.exists_positive_source_dilation
    hFc hFd hFU hF0 hFinf hGc hGd hGU hG0 hGinf
  have hGc' : ContinuousOn (fun z : ℂ => G ((a:ℂ)*z)) {z | 0 ≤ z.im} := by
    apply hGc.comp (continuous_const.mul continuous_id).continuousOn
    intro z hz
    change 0 ≤ ((a:ℂ)*z).im
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      using mul_nonneg ha.le hz
  have hEqC := eqOn_closed_halfplane_of_eqOn_upper hFc hGc' hEq
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hscale : Tendsto (fun t : ℝ => Real.sqrt a*t) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have hG := (hGas.comp hscale).const_mul ((Real.sqrt a:ℝ):ℂ)
  have heq : (fun t : ℝ => ((Real.sqrt a:ℝ):ℂ)*
      (G ((-((Real.sqrt a*t)^2):ℝ):ℂ)/(((Real.sqrt a*t:ℝ):ℂ)*I)))
      =ᶠ[atTop] (fun t : ℝ => F ((-(t^2):ℝ):ℂ)/((t:ℂ)*I)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have harg : ((-((Real.sqrt a*t)^2):ℝ):ℂ) = (a:ℂ)*((-(t^2):ℝ):ℂ) := by
      have hreal : -((Real.sqrt a*t)^2) = a*(-(t^2)) := by
        rw [mul_pow,Real.sq_sqrt ha.le]
        ring
      exact_mod_cast hreal
    have hboundary : ((-(t^2):ℝ):ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by
      change 0 ≤ (((-(t^2):ℝ):ℂ)).im
      simp only [Complex.ofReal_im,le_refl]
    have hboundaryEq : F ((-(t^2):ℝ):ℂ) = G ((a:ℂ)*((-(t^2):ℝ):ℂ)) :=
      hEqC hboundary
    rw [harg,← hboundaryEq]
    have hsn : ((Real.sqrt a:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have htn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp
  have hlim : Tendsto (fun t : ℝ => F ((-(t^2):ℝ):ℂ)/((t:ℂ)*I))
      atTop (𝓝 ((Real.sqrt a:ℝ):ℂ)) := by
    simpa only [mul_one] using hG.congr' heq
  have hsone : Real.sqrt a = 1 := by
    have heq' : ((Real.sqrt a:ℝ):ℂ) = 1 := tendsto_nhds_unique hlim hFas
    exact_mod_cast heq'
  have haone : a = 1 := by
    have hsq := Real.sq_sqrt ha.le
    rw [hsone] at hsq
    simpa using hsq.symm
  intro z hz
  simpa only [haone,Complex.ofReal_one,one_mul] using hEq hz

#print axioms negative_normalized_maps_eqOn

end Cantor.InverseSpectral.Comb.Data
