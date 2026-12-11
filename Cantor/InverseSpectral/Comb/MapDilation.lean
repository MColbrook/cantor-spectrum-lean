module

public import Cantor.InverseSpectral.Comb.StripCoordinates

/-! # Actual zero/infinity comb maps differ by a positive source dilation

Canonical strip uniqueness is applied to the two inverted maps after the
exponential strip coordinate. The distinct end limits and exclusion of
their finite fibers are proved from the genuine origin and infinity
approaches. No global boundary injectivity is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem exists_positive_source_dilation {F G : ℂ→ℂ}
    (hFc : ContinuousOn F {z | 0≤z.im}) (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0=0)
    (hFinf : Tendsto F (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ))
    (hGc : ContinuousOn G {z | 0≤z.im}) (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGU : BijOn G upperHalfPlaneSet D.domain) (hG0 : G 0=0)
    (hGinf : Tendsto G (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ)) :
    ∃a : ℝ,0<a ∧ EqOn F (fun z=>G ((a:ℂ)*z)) upperHalfPlaneSet := by
  let S : Set ℂ := {z | z.im∈Ioo 0 1}
  let C : Set ℂ := {z | z.im∈Icc 0 1}
  let u := invertedMap F∘exponentialCoordinate
  let v := invertedMap G∘exponentialCoordinate
  have hSC : S⊆C := fun z hz=>Ioo_subset_Icc_self hz
  have huc : ContinuousOn u C := (D.continuousOn_invertedMap hFc hFU).comp
    exponentialCoordinate_differentiable.continuous.continuousOn
      (fun z hz=>(exponentialCoordinate_closed z hz).1)
  have hvc : ContinuousOn v C := (D.continuousOn_invertedMap hGc hGU).comp
    exponentialCoordinate_differentiable.continuous.continuousOn
      (fun z hz=>(exponentialCoordinate_closed z hz).1)
  have hud : DifferentiableOn ℂ u S := (D.differentiableOn_invertedMap hFc hFd hFU).comp
    exponentialCoordinate_differentiable.differentiableOn exponentialCoordinate_bijOn.mapsTo
  have hvd : DifferentiableOn ℂ v S := (D.differentiableOn_invertedMap hGc hGd hGU).comp
    exponentialCoordinate_differentiable.differentiableOn exponentialCoordinate_bijOn.mapsTo
  have huΩ : BijOn u S D.invertedDomain := (D.bijOn_invertedMap hFU).comp exponentialCoordinate_bijOn
  have hvΩ : BijOn v S D.invertedDomain := (D.bijOn_invertedMap hGU).comp exponentialCoordinate_bijOn
  have hub := (D.strip_end_atBot hFc hFU hF0).mono_left
    (inf_le_inf le_rfl (principal_mono.mpr hSC))
  have hut := (strip_end_atTop hFinf).mono_left
    (inf_le_inf le_rfl (principal_mono.mpr hSC))
  have hvb := D.strip_end_atBot hGc hGU hG0
  have hvt := strip_end_atTop hGinf
  have hnotOrigin : invertedOrigin∉v '' C := by
    rintro ⟨z,hz,hval⟩
    have hzero := D.invertedMap_eq_origin_only_zero hGc hGd hGU hGinf hG0
      (exponentialCoordinate_closed z hz).1 hval
    exact (exponentialCoordinate_closed z hz).2 hzero
  have hnotZero : (0:ℂ)∉v '' C := by
    rintro ⟨z,hz,hval⟩
    exact D.invertedMap_ne_zero_closed hGc hGU (exponentialCoordinate_closed z hz).1 hval
  obtain ⟨c,hc⟩ := exists_eqOn_add_of_bijOn_of_notMem_image huc hvc hud hvd huΩ hvΩ
    invertedOrigin_ne_zero hub hut hvb hvt hnotOrigin hnotZero
  let a := Real.exp (Real.pi*c)
  have hshift (w : ℂ) : exponentialCoordinate (w+(c:ℂ))=(a:ℂ)*exponentialCoordinate w := by
    dsimp [exponentialCoordinate,a]
    rw [mul_add,Complex.exp_add,Complex.ofReal_exp]
    push_cast
    ring
  refine ⟨a,Real.exp_pos _,?_⟩
  intro z hz
  obtain ⟨w,hw,hwz⟩ := exponentialCoordinate_bijOn.surjOn hz
  have hval := hc (hSC hw)
  change invertedMap F (exponentialCoordinate w)=
    invertedMap G (exponentialCoordinate (w+(c:ℂ))) at hval
  rw [hshift,hwz] at hval
  exact sub_left_injective (inv_injective hval)

#print axioms exists_positive_source_dilation

end Cantor.InverseSpectral.Comb.Data
