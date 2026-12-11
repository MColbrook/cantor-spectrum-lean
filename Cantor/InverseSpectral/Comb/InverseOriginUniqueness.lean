module

public import Cantor.InverseSpectral.Comb.AutomorphismRayDilation
public import Cantor.InverseSpectral.Comb.FinitePrevertices.InverseInfinity
public import Cantor.InverseSpectral.Comb.NegativeRayUniqueness

/-! # Normalized uniqueness without a supplied boundary extension

The unknown map is only holomorphic and bijective on the open half-plane.
Its actual inverse-origin limit and one escaping interior sequence fix
the two ends of the automorphism comparing it with a known closed map.
Its actual negative-ray boundary limits then fix the dilation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem exists_dilation_of_inverse_origin {A G : ℂ → ℂ}
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet D.domain)
    (hAi0 : Tendsto (invFunOn A upperHalfPlaneSet) (𝓝[D.domain] 0) (𝓝 0))
    (hGc : ContinuousOn G {z | 0 ≤ z.im})
    (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGb : BijOn G upperHalfPlaneSet D.domain) (hG0 : G 0 = 0)
    {r : ℕ → ℂ} (hrH : ∀n, r n ∈ upperHalfPlaneSet)
    (hr : Tendsto r atTop (cobounded ℂ))
    (hAr : Tendsto (A ∘ r) atTop (cobounded ℂ)) :
    ∃l : ℝ, 0 < l ∧ EqOn G (fun z => A (z * (l : ℂ))) upperHalfPlaneSet := by
  let P := invFunOn A upperHalfPlaneSet ∘ G
  have hAid : DifferentiableOn ℂ (invFunOn A upperHalfPlaneSet) D.domain := by
    rw [←hAb.image_eq]
    exact hAd.invFunOn isOpen_upperHalfPlaneSet hAb.injOn
  have hPd : DifferentiableOn ℂ P upperHalfPlaneSet := hAid.comp hGd hGb.mapsTo
  have hPb : BijOn P upperHalfPlaneSet upperHalfPlaneSet :=
    (hAb.symm hAb.invOn_invFunOn.symm).comp hGb
  have h0cl : (0 : ℂ) ∈ closure upperHalfPlaneSet := by
    rw [closure_upper_eq_closed_halfplane]
    simp
  obtain ⟨a, haH, ha⟩ := mem_closure_iff_seq_limit.mp h0cl
  have hGa : Tendsto (G ∘ a) atTop (𝓝[D.domain] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun n => hGb.mapsTo (haH n))⟩
    have harg : Tendsto a atTop (𝓝[{z : ℂ | 0 ≤ z.im}] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall
        (fun n => (show 0 ≤ (a n).im from (haH n).le))⟩
    simpa only [hG0, Function.comp_def] using (hGc 0 (by simp)).tendsto.comp harg
  have hPa : Tendsto (P ∘ a) atTop (𝓝 0) := hAi0.comp hGa
  let b : ℕ → ℂ := fun n => invFunOn G upperHalfPlaneSet (A (r n))
  have hbH : ∀n, b n ∈ upperHalfPlaneSet :=
    fun n => hGb.surjOn.mapsTo_invFunOn (hAb.mapsTo (hrH n))
  have hb : Tendsto b atTop (cobounded ℂ) := by
    apply tendsto_cobounded_of_continuousOn_factor hGc
      (Eventually.of_forall (fun n => (hbH n).le))
    · exact Eventually.of_forall (fun n => invFunOn_eq (hGb.surjOn (hAb.mapsTo (hrH n))))
    · exact hAr
  have hPbInf : Tendsto (P ∘ b) atTop (cobounded ℂ) := by
    have heq : P ∘ b = r := by
      funext n
      dsimp only [P, b, Function.comp_apply]
      rw [invFunOn_eq (hGb.surjOn (hAb.mapsTo (hrH n)))]
      exact hAb.injOn.leftInvOn_invFunOn (hrH n)
    rw [heq]
    exact hr
  obtain ⟨l, hl, hP⟩ := exists_positive_dilation_of_automorphism_end_sequences
    hPd hPb haH hbH ha hPa hb hPbInf
  refine ⟨l, hl, ?_⟩
  intro z hz
  have heq : A (P z) = G z := invFunOn_eq (hAb.surjOn (hGb.mapsTo hz))
  rw [hP hz] at heq
  exact heq.symm

theorem negative_normalized_eqOn_of_inverse_origin {A G : ℂ → ℂ} {B : ℝ → ℂ}
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet D.domain)
    (hAi0 : Tendsto (invFunOn A upperHalfPlaneSet) (𝓝[D.domain] 0) (𝓝 0))
    (hGc : ContinuousOn G {z | 0 ≤ z.im})
    (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGb : BijOn G upperHalfPlaneSet D.domain) (hG0 : G 0 = 0)
    {r : ℕ → ℂ} (hrH : ∀n, r n ∈ upperHalfPlaneSet)
    (hr : Tendsto r atTop (cobounded ℂ))
    (hAr : Tendsto (A ∘ r) atTop (cobounded ℂ))
    (hAneg : ∀y : ℝ, 0 < y →
      Tendsto A (𝓝[upperHalfPlaneSet] (((-(y^2) : ℝ) : ℂ))) (𝓝 (B y)))
    (hAas : Tendsto (fun y : ℝ => B y / ((y : ℂ) * I)) atTop (𝓝 1))
    (hGas : Tendsto (fun y : ℝ => G (((-(y^2) : ℝ) : ℂ)) / ((y : ℂ) * I))
      atTop (𝓝 1)) : EqOn A G upperHalfPlaneSet := by
  obtain ⟨l, hl, hEq⟩ := D.exists_dilation_of_inverse_origin
    hAd hAb hAi0 hGc hGd hGb hG0 hrH hr hAr
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hboundary (y : ℝ) (hy : 0 < y) :
      G (((-(y^2) : ℝ) : ℂ)) = B (Real.sqrt l * y) := by
    let x : ℂ := (((-(y^2) : ℝ) : ℂ))
    have hx : x ∈ closure upperHalfPlaneSet := by
      rw [closure_upper_eq_closed_halfplane]
      change 0 ≤ x.im
      simp only [x, Complex.ofReal_im, le_refl]
    haveI : (𝓝[upperHalfPlaneSet] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hscale : Tendsto (fun z : ℂ => z * (l : ℂ)) (𝓝[upperHalfPlaneSet] x)
        (𝓝[upperHalfPlaneSet] (x * (l : ℂ))) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_id.mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      apply eventually_nhdsWithin_of_forall
      intro z hz
      change 0 < (z * (l : ℂ)).im
      simpa only [mul_im, ofReal_im, ofReal_re, mul_zero, zero_add] using mul_pos hz hl
    have harg : x * (l : ℂ) = (((-((Real.sqrt l * y)^2) : ℝ) : ℂ)) := by
      dsimp [x]
      have heq : -(y^2) * l = -((Real.sqrt l * y)^2) := by
        rw [mul_pow, Real.sq_sqrt hl.le]
        ring
      exact_mod_cast heq
    rw [harg] at hscale
    have hA := (hAneg (Real.sqrt l * y) (mul_pos hs hy)).comp hscale
    have hG : Tendsto G (𝓝[upperHalfPlaneSet] x) (𝓝 (G x)) := by
      have hx0 : x ∈ {z : ℂ | 0 ≤ z.im} := by
        change 0 ≤ x.im
        simp only [x, Complex.ofReal_im, le_refl]
      exact (hGc x hx0).tendsto.mono_left
        (nhdsWithin_mono _ (fun z hz => (show 0 ≤ z.im from hz.le)))
    exact tendsto_nhds_unique hG
      (hA.congr' (eventually_nhdsWithin_of_forall (fun z hz => (hEq hz).symm)))
  have hscale : Tendsto (fun y : ℝ => Real.sqrt l * y) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have hB := (hAas.comp hscale).const_mul ((Real.sqrt l : ℝ) : ℂ)
  have heq : (fun y : ℝ => ((Real.sqrt l : ℝ) : ℂ) *
      (B (Real.sqrt l * y) / (((Real.sqrt l * y : ℝ) : ℂ) * I)))
      =ᶠ[atTop] (fun y : ℝ => G (((-(y^2) : ℝ) : ℂ)) / ((y : ℂ) * I)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [←hboundary y hy]
    have hsn : ((Real.sqrt l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hyn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    push_cast
    field_simp
  have hlim : Tendsto (fun y : ℝ => G (((-(y^2) : ℝ) : ℂ)) / ((y : ℂ) * I))
      atTop (𝓝 ((Real.sqrt l : ℝ) : ℂ)) := by
    simpa only [mul_one] using hB.congr' heq
  have hsone : Real.sqrt l = 1 := by
    have h := tendsto_nhds_unique hlim hGas
    exact_mod_cast h
  have hlone : l = 1 := by
    have hsq := Real.sq_sqrt hl.le
    rw [hsone] at hsq
    simpa using hsq.symm
  intro z hz
  simpa only [hlone, Complex.ofReal_one, mul_one] using (hEq hz).symm

#print axioms exists_dilation_of_inverse_origin
#print axioms negative_normalized_eqOn_of_inverse_origin

end Cantor.InverseSpectral.Comb.Data
