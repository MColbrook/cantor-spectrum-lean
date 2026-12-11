module

public import Cantor.InverseSpectral.DirectCauchy.NontangentialClass
public import Cantor.InverseSpectral.DirectCauchy.SubharmonicFoldedPoisson

/-! # Genuine vertical restrictions of nontangential traces

Vertical approaches belong to every fixed positive aperture. The proof
maps the positive real neighborhood filter into the actual cone filter;
no reverse inference from nontangential to full boundary limits is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem upper_vertical_tendsto_cone (x : ℝ) {aperture : ℝ} (ha : 0<aperture) :
    Tendsto (fun eta : ℝ => (x:ℂ)+(eta:ℂ)*I) (𝓝[>] 0)
      (𝓝[upperNontangentialCone x aperture] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun eta : ℝ => (x:ℂ)+(eta:ℂ)*I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    simpa only [ofReal_zero,zero_mul,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with eta heta
    constructor
    · simpa only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,mem_Ioi] using heta
    · simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,sub_self,abs_zero,
        add_im,ofReal_im,mul_I_im,zero_add]
      exact mul_nonneg ha.le heta.le

theorem lower_vertical_tendsto_cone (x : ℝ) {aperture : ℝ} (ha : 0<aperture) :
    Tendsto (fun eta : ℝ => (x:ℂ)-(eta:ℂ)*I) (𝓝[>] 0)
      (𝓝[lowerNontangentialCone x aperture] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun eta : ℝ => (x:ℂ)-(eta:ℂ)*I) :=
      continuous_const.sub (continuous_ofReal.mul continuous_const)
    simpa only [ofReal_zero,zero_mul,sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with eta heta
    constructor
    · simpa only [sub_im,ofReal_im,mul_I_im,ofReal_re,zero_sub] using neg_neg_of_pos heta
    · simp only [sub_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,sub_zero,sub_self,abs_zero,
        sub_im,ofReal_im,mul_I_im,ofReal_re,zero_sub,neg_neg]
      exact mul_nonneg ha.le heta.le

theorem HasUpperNontangentialTrace.tendsto_vertical {F : ℂ→ℂ} {x : ℝ} {a : ℂ}
    (h : HasUpperNontangentialTrace F x a) :
    Tendsto (fun eta : ℝ => F ((x:ℂ)+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 a) :=
  (h 1 zero_lt_one).comp (upper_vertical_tendsto_cone x zero_lt_one)

theorem HasLowerNontangentialTrace.tendsto_vertical {F : ℂ→ℂ} {x : ℝ} {a : ℂ}
    (h : HasLowerNontangentialTrace F x a) :
    Tendsto (fun eta : ℝ => F ((x:ℂ)-(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 a) :=
  (h 1 zero_lt_one).comp (lower_vertical_tendsto_cone x zero_lt_one)

theorem upper_vertical_tendsto_carrier_complement (K : Set ℝ) (x : ℝ) :
    Tendsto (fun eta : ℝ => (x:ℂ)+(eta:ℂ)*I) (𝓝[>] 0)
      (𝓝[(realCarrier K)ᶜ] (x:ℂ)) := by
  exact (upper_vertical_tendsto_cone x zero_lt_one).mono_right
    (nhdsWithin_mono _ (fun z hz h => (ne_of_gt hz.1) h.1))

theorem lower_vertical_tendsto_carrier_complement (K : Set ℝ) (x : ℝ) :
    Tendsto (fun eta : ℝ => (x:ℂ)-(eta:ℂ)*I) (𝓝[>] 0)
      (𝓝[(realCarrier K)ᶜ] (x:ℂ)) := by
  exact (lower_vertical_tendsto_cone x zero_lt_one).mono_right
    (nhdsWithin_mono _ (fun z hz h => (ne_of_lt hz.1) h.1))

theorem tendsto_damped_positive_part_zero {X : Type*} {l : Filter X}
    {f H U : X→ℝ} {c P epsilon : ℝ}
    (hf : Tendsto f l (𝓝 c)) (hc : c≤P)
    (hH : ∀a : ℝ,a<P → ∀ᶠx in l,a≤H x)
    (he : 0≤epsilon) (hU : ∀ᶠx in l,0≤U x) :
    Tendsto (fun x => max (f x-H x-epsilon*U x) 0) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun x => ha.trans_le (le_max_right _ _))
  · intro b hb
    have ht := hf.eventually (gt_mem_nhds (show c<c+b/4 by linarith))
    have hlow := hH (P-b/4) (by linarith)
    filter_upwards [ht,hlow,hU] with x hx hHx hUx
    apply max_lt
    · have hprod := mul_nonneg he hUx
      linarith
    · exact hb

#print axioms upper_vertical_tendsto_cone
#print axioms lower_vertical_tendsto_cone
#print axioms HasUpperNontangentialTrace.tendsto_vertical
#print axioms HasLowerNontangentialTrace.tendsto_vertical
#print axioms upper_vertical_tendsto_carrier_complement
#print axioms lower_vertical_tendsto_carrier_complement
#print axioms tendsto_damped_positive_part_zero

end Cantor.InverseSpectral.DirectCauchy
