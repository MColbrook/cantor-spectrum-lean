module

public import Cantor.InverseSpectral.DirectCauchy.HolomorphicNormPower
public import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
public import Mathlib.MeasureTheory.Group.Prod

/-! # Actual submean invariance under measure-preserving isometries

The literal ball preimage and the proved average change-of-variables
formula transport the local submean inequality. Translation is an
explicit application using the canonical Haar-preserving translation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open scoped Topology ENNReal

theorem setAverage_ball_comp_measurable_isometry (e : ℂ ≃ᵐ ℂ) (he : Isometry e)
    (hvol : MeasurePreserving e volume volume) (u : ℂ→ℝ) (x : ℂ) (r : ℝ) :
    (⨍y in ball x r,u (e y))=⨍y in ball (e x) r,u y := by
  have hmap : volume.map e=(1:ℝ≥0∞) • volume := by simpa only [one_smul] using hvol.map_eq
  have hpre : e ⁻¹' ball (e x) r=ball x r := by
    ext y
    simp only [mem_preimage,mem_ball,he.dist_eq]
  have ht := setAverage_comp_preimage_of_map_eq_smul hmap (by simp) (by simp) u (ball (e x) r)
  rw [hpre] at ht
  exact ht

theorem subharmonicOn_comp_measurable_isometry {u : ℂ→ℝ} {U : Set ℂ}
    (hu : SubharmonicOn u U) (e : ℂ ≃ᵐ ℂ) (he : Isometry e)
    (hvol : MeasurePreserving e volume volume) :
    SubharmonicOn (fun z => u (e z)) (e ⁻¹' U) := by
  refine ⟨hu.continuousOn.comp he.continuous.continuousOn (fun _ hz => hz),?_⟩
  intro x hx
  exact (hu.frequently_le_setAverage (e x) hx).mono (fun r hr => by
    rw [setAverage_ball_comp_measurable_isometry e he hvol u x r]
    exact hr)

theorem subharmonicOn_comp_add_right {u : ℂ→ℝ} {U : Set ℂ}
    (hu : SubharmonicOn u U) (a : ℂ) :
    SubharmonicOn (fun z => u (z+a)) ((fun z => z+a) ⁻¹' U) := by
  let e : ℂ ≃ᵐ ℂ := MeasurableEquiv.addRight a
  have he : Isometry e := isometry_iff_dist_eq.mpr (fun x y => by
    change dist (x+a) (y+a)=dist x y
    exact dist_add_right _ _ _)
  have hvol : MeasurePreserving e volume volume := measurePreserving_add_right volume a
  exact subharmonicOn_comp_measurable_isometry hu e he hvol

#print axioms setAverage_ball_comp_measurable_isometry
#print axioms subharmonicOn_comp_measurable_isometry
#print axioms subharmonicOn_comp_add_right

end Cantor.InverseSpectral.DirectCauchy
