module

public import Cantor.InverseSpectral.Realization.BoundedBoundary
public import Cantor.InverseSpectral.Realization.BoundaryUniqueness

/-!
# Actual finite boundary values for the bounded reciprocal of a Pick function

For a genuine holomorphic Pick function, `1/(F+i)` is bounded by one and
therefore has finite boundary values by `BoundedBoundary.lean`. At every
nonzero value of that boundary function, inversion gives the actual finite
boundary value of `F` itself. The possible zero-boundary set must still be
proved null by boundary uniqueness; it is not discarded as an assumption.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology

def pickReciprocal (F : ℂ → ℂ) (z : ℂ) : ℂ := (F z+I)⁻¹

theorem differentiableOn_pickReciprocal {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im) :
    DifferentiableOn ℂ (pickReciprocal F) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  exact ((hF z hz).add_const I).inv (add_I_ne_zero_of_im_nonneg (him z hz))

theorem norm_pickReciprocal_le_one {F : ℂ → ℂ}
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖pickReciprocal F z‖ ≤ 1 := by
  have hnorm : 1 ≤ ‖F z+I‖ := one_le_norm_add_I_of_im_nonneg (him z hz)
  rw [pickReciprocal, norm_inv]
  simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one hnorm

/-- Finite nontangential boundary values of the actual bounded reciprocal are
constructed, and inversion recovers the original function wherever the
constructed reciprocal boundary value is nonzero. -/
theorem exists_ae_pickReciprocal_boundary {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im) :
    ∃ b : ℝ → ℂ, Measurable b ∧ ∀ᵐ x : ℝ ∂volume, ∀ alpha : ℝ,
      Tendsto (pickReciprocal F) (nontangentialFilter alpha x) (𝓝 (b x)) ∧
      (b x ≠ 0 → Tendsto F (nontangentialFilter alpha x) (𝓝 ((b x)⁻¹-I))) := by
  obtain ⟨b,hmeas,hb⟩ := exists_ae_tendsto_bounded_upper (differentiableOn_pickReciprocal hF him)
    fun _ hz => norm_pickReciprocal_le_one him hz
  refine ⟨b, hmeas, hb.mono fun x hx alpha => ⟨hx alpha, ?_⟩⟩
  intro hbx
  have hlim := ((hx alpha).inv₀ hbx).sub_const I
  simpa only [pickReciprocal, inv_inv, add_sub_cancel_right] using hlim

/-- Every genuine Pick function has a constructed finite measurable
nontangential boundary value almost everywhere. Zero reciprocal boundary
values have been proved null by the actual boundary uniqueness theorem. -/
theorem exists_measurable_ae_pick_boundary {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im) :
    ∃ b : ℝ → ℂ, Measurable b ∧ ∀ᵐ x : ℝ ∂volume, ∀ alpha : ℝ,
      Tendsto F (nontangentialFilter alpha x) (𝓝 (b x)) := by
  obtain ⟨b,hmeas,hb⟩ := exists_ae_pickReciprocal_boundary hF him
  have hnonzero : pickReciprocal F I ≠ 0 := inv_ne_zero
    (add_I_ne_zero_of_im_nonneg (him I (by norm_num [UpperHalfPlane.upperHalfPlaneSet])))
  have hbnz := ae_ne_zero_bounded_upper_boundary (differentiableOn_pickReciprocal hF him)
    (fun _ hz => norm_pickReciprocal_le_one him hz) hnonzero hmeas
    (hb.mono fun _ hx alpha => (hx alpha).1)
  refine ⟨fun x => (b x)⁻¹-I, hmeas.inv.sub measurable_const, ?_⟩
  filter_upwards [hb,hbnz] with x hx hnx
  exact fun alpha => (hx alpha).2 hnx

#print axioms differentiableOn_pickReciprocal
#print axioms norm_pickReciprocal_le_one
#print axioms exists_ae_pickReciprocal_boundary
#print axioms exists_measurable_ae_pick_boundary

end Cantor.InverseSpectral.Realization
