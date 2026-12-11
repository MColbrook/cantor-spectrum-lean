module

public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.NearCarrierMass
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-! # Almost-everywhere local domination and the actual far-field bound

The boundary comparison permits an exceptional set null for the actual
point measure. The far-field estimate uses actual support in the unit
interval and the literal finite Cauchy transform. No density or boundary
regularity of that finite measure is required.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary

theorem boundary_integral_lower_of_near_carrier_ball_ae {K : Set ℝ} (hK : MeasurableSet K)
    (hpositive : ∀f : C(K,ℝ),(∀x,0≤f x) →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    {c x r eta A : ℝ} (hr : 0<r) (hxc : |x-c|≤r)
    (hvol : eta*r≤volume.real (K∩ball c r))
    (mu : Measure K) (hmu : IsHarmonicMeasureAtPoint K ((x:ℂ)+(r:ℂ)*I) mu)
    {g : K→ℝ} (hg : Integrable g mu) (hg0 : ∀t,0≤g t) (hA : 0≤A)
    (hgb : ∀ᵐt∂mu,t.val∈ball c r → A≤g t) :
    eta/(5*Real.pi)*A≤∫t,g t∂mu := by
  classical
  let g' : K→ℝ := fun t => if t.val∈ball c r then max A (g t) else g t
  have heq : g'=ᵐ[mu] g := by
    filter_upwards [hgb] with t ht
    dsimp only [g']
    by_cases h : t.val∈ball c r
    · rw [if_pos h,max_eq_right (ht h)]
    · rw [if_neg h]
  have hg'0 (t : K) : 0≤g' t := by
    dsimp only [g']
    split_ifs
    · exact hA.trans (le_max_left _ _)
    · exact hg0 t
  have hgb' (t : K) (ht : t.val∈ball c r) : A≤g' t := by
    dsimp only [g']
    rw [if_pos ht]
    exact le_max_left _ _
  have h := boundary_integral_lower_of_near_carrier_ball hK hpositive hr hxc hvol mu hmu
    (hg.congr heq.symm) hg'0 hA hgb'
  rwa [integral_congr_ae heq] at h

theorem norm_cauchy_transform_le_mass_far {K : Set ℝ} (hK01 : K⊆Icc (0:ℝ) 1)
    (nu : Measure ℝ) [IsFiniteMeasure nu] (hnu : ∀ᵐt∂nu,t∈K)
    {z : ℂ} (hz : 2≤‖z‖) : ‖resolventTransform nu z‖≤nu.real univ := by
  rw [resolventTransform_apply]
  have hbound : ∀ᵐt∂nu,‖resolvent (R:=ℝ) z t‖≤1 := by
    filter_upwards [hnu] with t ht
    have ht01 := hK01 ht
    have htn : ‖(t:ℂ)‖≤1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht01.1] using ht01.2
    have hden : 1≤‖(t:ℂ)-z‖ := by
      have h := norm_le_norm_sub_add z (t:ℂ)
      rw [norm_sub_rev z (t:ℂ)] at h
      linarith
    rw [Complex.resolvent_real_eq_inv,norm_inv]
    simpa only [inv_one] using inv_anti₀ zero_lt_one hden
  simpa only [one_mul] using!
    norm_integral_le_of_norm_le_const (μ:=nu) (f:=resolvent (R:=ℝ) z) hbound

#print axioms boundary_integral_lower_of_near_carrier_ball_ae
#print axioms norm_cauchy_transform_le_mass_far

end Cantor.InverseSpectral.DirectCauchy
