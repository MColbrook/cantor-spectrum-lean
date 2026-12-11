module

public import Cantor.InverseSpectral.Comb.OriginFiber
public import TauCeti.Analysis.Complex.UpperHalfPlane.Log
public import TauCeti.Analysis.Complex.Conformal.Strip.Automorphism

/-! # Actual inverted comb maps in a strip coordinate

The two ends are finite and distinct. Genuine origin-fiber uniqueness and
properness at infinity exclude both end values at every finite strip
point, exactly the hypotheses of canonical strip-map uniqueness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators OnePoint

def exponentialCoordinate (z : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*z)

theorem exponentialCoordinate_bijOn :
    BijOn exponentialCoordinate {z : ℂ | z.im∈Ioo 0 1} upperHalfPlaneSet := by
  simpa only [exponentialCoordinate,Complex.ofReal_zero,add_zero] using! bijOn_exp_pi_mul_add_strip 0

theorem exponentialCoordinate_closed (z : ℂ) (hz : z.im∈Icc 0 1) :
    0≤(exponentialCoordinate z).im ∧ exponentialCoordinate z≠0 := by
  simpa only [exponentialCoordinate,Complex.ofReal_zero,add_zero,mem_singleton_iff,Set.mem_sdiff,Set.mem_setOf_eq] using!
    (bijOn_exp_pi_mul_add_closedStrip 0).mapsTo hz

theorem exponentialCoordinate_differentiable : Differentiable ℂ exponentialCoordinate :=
  ((differentiable_const _).mul differentiable_id).cexp

variable {J : Type*} [Countable J] (D : Comb.Data J)

def invertedMap (K : ℂ→ℂ) (z : ℂ) : ℂ := (K z-exteriorPoint)⁻¹
def invertedOrigin : ℂ := (0-exteriorPoint)⁻¹

theorem invertedOrigin_ne_zero : invertedOrigin≠0 := by
  apply inv_ne_zero
  intro he
  have hr := congrArg Complex.re he
  norm_num [exteriorPoint] at hr

variable {K : ℂ→ℂ}
  (hKc : ContinuousOn K {z | 0≤z.im}) (hKd : DifferentiableOn ℂ K upperHalfPlaneSet)
  (hKU : BijOn K upperHalfPlaneSet D.domain)
  (hKinf : Tendsto K (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ)) (hK0 : K 0=0)

include hKc hKU in
theorem map_sub_exterior_ne_zero {z : ℂ} (hz : 0≤z.im) : K z-exteriorPoint≠0 := by
  apply sub_ne_zero.mpr
  intro he
  exact D.exteriorPoint_not_mem_closure (he ▸ D.mapsTo_closed_halfplane_closure hKc hKU hz)

include hKc hKU in
theorem continuousOn_invertedMap : ContinuousOn (invertedMap K) {z | 0≤z.im} :=
  (hKc.sub continuousOn_const).inv₀ (fun z hz=>D.map_sub_exterior_ne_zero hKc hKU hz)

include hKc hKd hKU in
theorem differentiableOn_invertedMap : DifferentiableOn ℂ (invertedMap K) upperHalfPlaneSet :=
  (hKd.sub_const exteriorPoint).inv (fun z hz=>D.map_sub_exterior_ne_zero hKc hKU (le_of_lt hz))

include hKU in
theorem bijOn_invertedMap : BijOn (invertedMap K) upperHalfPlaneSet D.invertedDomain := by
  have hphi : BijOn (fun z : ℂ=>(z-exteriorPoint)⁻¹) D.domain D.invertedDomain :=
    (inv_injective.comp (sub_left_injective (b:=exteriorPoint))).injOn.bijOn_image
  exact hphi.comp hKU

include hKinf in
theorem tendsto_invertedMap_infty :
    Tendsto (invertedMap K) (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (𝓝 0) :=
  tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded exteriorPoint).comp hKinf)

include hKc hKU in
theorem invertedMap_ne_zero_closed {z : ℂ} (hz : 0≤z.im) : invertedMap K z≠0 :=
  inv_ne_zero (D.map_sub_exterior_ne_zero hKc hKU hz)

include hKc hKd hKU hKinf hK0 in
theorem invertedMap_eq_origin_only_zero {z : ℂ} (hz : 0≤z.im)
    (he : invertedMap K z=invertedOrigin) : z=0 := by
  have hKz : K z=0 := by
    change (K z-exteriorPoint)⁻¹=(0-exteriorPoint)⁻¹ at he
    exact sub_left_injective (inv_injective he)
  by_cases hzi : z.im=0
  · have hreal : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hzi.symm)
    have hrez : z.re=0 := D.origin_fiber_subsingleton hKc hKd hKU hKinf
      (by change K (z.re:ℂ)=0;rw [hreal];exact hKz) (by change K (0:ℂ)=0;exact hK0)
    exact Complex.ext hrez hzi
  · have hzU := hKU.mapsTo (lt_of_le_of_ne hz (Ne.symm hzi))
    have hr : 0<(K z).re := hzU.1
    simpa only [hKz,Complex.zero_re,lt_self_iff_false] using hr

include hKc hKU hK0 in
theorem strip_end_atBot :
    Tendsto (invertedMap K∘exponentialCoordinate)
      (comap Complex.re atBot⊓𝓟 {z : ℂ | z.im∈Icc 0 1}) (𝓝 invertedOrigin) := by
  have hE : Tendsto exponentialCoordinate
      (comap Complex.re atBot⊓𝓟 {z : ℂ | z.im∈Icc 0 1}) (𝓝[{z : ℂ | 0≤z.im}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [exponentialCoordinate,Complex.ofReal_zero,add_zero] using!
        (tendsto_exp_pi_mul_add_comap_re_atBot 0).mono_left inf_le_left
    · exact mem_inf_of_right (mem_principal.mpr (fun z hz=>(exponentialCoordinate_closed z hz).1))
  have h := (D.continuousOn_invertedMap hKc hKU 0 (by simp)).tendsto.comp hE
  simpa only [invertedMap,invertedOrigin,hK0] using! h

include hKinf in
theorem strip_end_atTop :
    Tendsto (invertedMap K∘exponentialCoordinate)
      (comap Complex.re atTop⊓𝓟 {z : ℂ | z.im∈Icc 0 1}) (𝓝 0) := by
  have hE : Tendsto exponentialCoordinate
      (comap Complex.re atTop⊓𝓟 {z : ℂ | z.im∈Icc 0 1})
      (cobounded ℂ⊓𝓟 {z : ℂ | 0≤z.im}) := by
    apply tendsto_inf.mpr
    constructor
    · simpa only [exponentialCoordinate,Complex.ofReal_zero,add_zero] using!
        (tendsto_exp_pi_mul_add_comap_re_atTop 0).mono_left inf_le_left
    · exact tendsto_principal.mpr (mem_inf_of_right (mem_principal.mpr
        (fun z hz=>(exponentialCoordinate_closed z hz).1)))
  exact (tendsto_invertedMap_infty hKinf).comp hE

#print axioms invertedMap_eq_origin_only_zero
#print axioms strip_end_atBot
#print axioms strip_end_atTop

end Cantor.InverseSpectral.Comb.Data
