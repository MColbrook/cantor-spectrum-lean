module

public import Cantor.InverseSpectral.Comb.MapDilation

/-! # Uniqueness with the actual square-root normalization

The positive source dilation of genuine zero/infinity comb maps is fixed
by their coefficient-one square-root asymptotics. The argument uses the
actual principal complex power and the imaginary ray inside the upper
half-plane. No boundary injectivity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators OnePoint

theorem tendsto_square_ratio_of_sqrt_ratio {F : ℂ→ℂ} {p : Filter ℂ}
    (h : Tendsto (fun z=>F z / z^((1/2:ℝ):ℂ)) p (𝓝 1)) :
    Tendsto (fun z=>(F z)^2/z) p (𝓝 1) := by
  have hroot (z : ℂ) : (z^((1/2:ℝ):ℂ))^2=z := by
    simpa using (Complex.cpow_nat_inv_pow z (n:=2) (by norm_num))
  simpa only [div_pow,hroot,one_pow] using h.pow 2

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem normalized_maps_eqOn {F G : ℂ→ℂ}
    (hFc : ContinuousOn F {z | 0≤z.im}) (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0=0)
    (hFinf : Tendsto F (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ))
    (hGc : ContinuousOn G {z | 0≤z.im}) (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGU : BijOn G upperHalfPlaneSet D.domain) (hG0 : G 0=0)
    (hGinf : Tendsto G (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ))
    (hFas : Tendsto (fun z=>F z / z^((1/2:ℝ):ℂ))
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 1))
    (hGas : Tendsto (fun z=>G z / z^((1/2:ℝ):ℂ))
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 1)) :
    EqOn F G upperHalfPlaneSet := by
  obtain ⟨a,ha,hEq⟩ := D.exists_positive_source_dilation
    hFc hFd hFU hF0 hFinf hGc hGd hGU hG0 hGinf
  have haxis := tendsto_ofReal_mul_I_cobounded_inf_principal_upperHalfPlaneSet
  have hat : Tendsto (fun t : ℝ=>a*t) atTop atTop := tendsto_id.const_mul_atTop ha
  have hF := (tendsto_square_ratio_of_sqrt_ratio hFas).comp haxis
  have hG := (tendsto_square_ratio_of_sqrt_ratio hGas).comp (haxis.comp hat)
  have hGa := hG.const_mul (a:ℂ)
  have heq : (fun t : ℝ=>(a:ℂ)*(G (((a*t:ℝ):ℂ)*I)^2/(((a*t:ℝ):ℂ)*I)))
      =ᶠ[atTop] (fun t : ℝ=>F ((t:ℂ)*I)^2/((t:ℂ)*I)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have htH : (t:ℂ)*I∈upperHalfPlaneSet := by
      simpa only [upperHalfPlaneSet,Set.mem_ofPred_eq,mul_I_im,ofReal_re] using ht
    have harg : ((a*t:ℝ):ℂ)*I=(a:ℂ)*((t:ℂ)*I) := by push_cast; ring
    rw [harg, hEq htH]
    have han : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have htn : (t:ℂ)*I≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') I_ne_zero
    field_simp
  have hlim : Tendsto (fun t : ℝ=>F ((t:ℂ)*I)^2/((t:ℂ)*I)) atTop (𝓝 (a:ℂ)) := by
    simpa only [mul_one] using hGa.congr' heq
  have haone : a=1 := by
    have hac : (a:ℂ)=1 := tendsto_nhds_unique hlim hF
    exact_mod_cast hac
  intro z hz
  simpa only [haone,Complex.ofReal_one,one_mul] using hEq hz

theorem eqOn_closed_halfplane_of_eqOn_upper {F G : ℂ→ℂ}
    (hFc : ContinuousOn F {z | 0≤z.im}) (hGc : ContinuousOn G {z | 0≤z.im})
    (hFG : EqOn F G upperHalfPlaneSet) : EqOn F G {z | 0≤z.im} := by
  apply hFG.of_subset_closure hFc hGc
  · intro z hz
    change 0<z.im at hz
    change 0≤z.im
    exact le_of_lt hz
  · rw [closure_upper_eq_closed_halfplane]

#print axioms tendsto_square_ratio_of_sqrt_ratio
#print axioms normalized_maps_eqOn
#print axioms eqOn_closed_halfplane_of_eqOn_upper

end Cantor.InverseSpectral.Comb.Data
