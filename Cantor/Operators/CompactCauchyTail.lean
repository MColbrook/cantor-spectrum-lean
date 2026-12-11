module

public import Cantor.InverseSpectral.FinitePickNormalization
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Actual planar decay of compactly supported Cauchy transforms

The bound uses the distance from a point to the actual compact real
support, including real exterior points. It does not impose a lower bound
on the imaginary part, which would be insufficient at planar infinity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter MeasureTheory Set TauCeti
open scoped Topology

theorem norm_resolventTransform_le_compact_support (mu : Measure ℝ) [IsFiniteMeasure mu]
    {R : ℝ} (hR : 0≤R) (hs : mu (Icc (-R) R)ᶜ=0) {z : ℂ} (hz : R<‖z‖) :
    ‖resolventTransform mu z‖≤(‖z‖-R)⁻¹*mu.real univ := by
  rw [resolventTransform_apply]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [show ∀ᵐx ∂mu,x∈Icc (-R) R from ae_iff.mpr hs] with x hx
  have hxR : ‖(x:ℂ)‖≤R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_le.mpr hx
  have hnorm : ‖z‖-R≤‖(x:ℂ)-z‖ := by
    have h := norm_sub_norm_le z (x:ℂ)
    rw [norm_sub_rev] at h
    linarith
  rw [Complex.resolvent_real_eq_inv,norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hz) hnorm

theorem tendsto_resolventTransform_cobounded_of_compact_support
    (mu : Measure ℝ) [IsFiniteMeasure mu] {R : ℝ} (hR : 0≤R)
    (hs : mu (Icc (-R) R)ᶜ=0) :
    Tendsto (resolventTransform mu) (cobounded ℂ) (𝓝 0) := by
  have hlim : Tendsto (fun z : ℂ=>(‖z‖-R)⁻¹*mu.real univ) (cobounded ℂ) (𝓝 0) := by
    have hden : Tendsto (fun z : ℂ=>‖z‖-R) (cobounded ℂ) atTop :=
      tendsto_atTop.mpr (fun b=>(tendsto_norm_cobounded_atTop.eventually_ge_atTop (b+R)).mono
        (fun z hz=>by linarith))
    simpa only [zero_mul,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hden).mul_const (mu.real univ)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with z hz
  exact norm_resolventTransform_le_compact_support mu hR hs hz

end Cantor.Operators

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti MeasureTheory UpperHalfPlane
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_finitePickLift_exact_compact_representation :
    ∃mu : Measure ℝ, IsFiniteMeasure mu ∧
      mu (Icc (-D.pickSupportRadius) D.pickSupportRadius)ᶜ=0 ∧
      ∀z∈upperHalfPlaneSet,D.finitePickLift z=z+resolventTransform mu z := by
  obtain ⟨mu,alpha,beta,hfinite,hbeta,hnull,hrep⟩ :=
    D.exists_finitePickLift_resolvent_representation
  letI : IsFiniteMeasure mu := hfinite
  have hb := (D.finitePickLift_coefficients_of_representation hrep).1
  have hrep' : ∀z∈upperHalfPlaneSet,
      D.finitePickLift z=(alpha:ℂ)+z+resolventTransform mu z := by
    simpa only [hb,Complex.ofReal_one,one_mul] using hrep
  have ha := D.finitePickLift_constant_zero hrep'
  refine ⟨mu,hfinite,hnull,?_⟩
  simpa only [ha,Complex.ofReal_zero,zero_add] using hrep'

theorem tendsto_finitePickLift_sub_id_cobounded :
    Tendsto (fun z=>D.finitePickLift z-z)
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 0) := by
  obtain ⟨mu,hfinite,hs,hrep⟩ := D.exists_finitePickLift_exact_compact_representation
  letI : IsFiniteMeasure mu := hfinite
  have hlim : Tendsto (resolventTransform mu) (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 0) :=
    (Cantor.Operators.tendsto_resolventTransform_cobounded_of_compact_support
    mu D.pickSupportRadius_pos.le hs).mono_left inf_le_left
  apply hlim.congr'
  change ∀ᶠz in cobounded ℂ⊓𝓟 upperHalfPlaneSet,
    resolventTransform mu z=D.finitePickLift z-z
  rw [eventually_inf_principal]
  exact Filter.Eventually.of_forall (fun z hz=>by rw [hrep z hz,add_sub_cancel_left])

end Cantor.InverseSpectral.Realization.FiniteGapData

#print axioms Cantor.Operators.norm_resolventTransform_le_compact_support
#print axioms Cantor.Operators.tendsto_resolventTransform_cobounded_of_compact_support
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.exists_finitePickLift_exact_compact_representation
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.tendsto_finitePickLift_sub_id_cobounded
