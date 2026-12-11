module

public import Cantor.InverseSpectral.Realization.KreinFunction

/-!
# The phase determined by a closed set and Dirichlet divisor data

The phase equals one half on the proposed spectrum, one on the portions
`(a_j, mu_j)` of the complementary gaps, and zero elsewhere. It determines an
actual positive measure bounded by Lebesgue measure, and hence the actual
analytic Krein function constructed in `KreinFunction.lean`.

This is a phase/analytic construction. Its spectral realization remains a
separate mathematical obligation; no arbitrary set-valued spectrum is defined.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Set MeasureTheory TauCeti
open scoped NNReal ENNReal

/-- The phase measure `xi(t) dt`; boundedness by one will give measure order
against Lebesgue measure. -/
def phaseMeasure (xi : ℝ → ℝ≥0) : Measure ℝ :=
  volume.withDensity fun t => (xi t : ℝ≥0∞)

theorem phaseMeasure_le_volume {xi : ℝ → ℝ≥0} (hxi : ∀ t, xi t ≤ 1) :
    phaseMeasure xi ≤ volume := by
  have h : (fun t => (xi t : ℝ≥0∞)) ≤ᵐ[volume] (1 : ℝ → ℝ≥0∞) := by
    filter_upwards [] with t
    change (xi t : ℝ≥0∞) ≤ 1
    exact_mod_cast hxi t
  exact (withDensity_mono h).trans_eq withDensity_one

variable {ι : Type*}

/-- The actual scalar phase determined by the spectral set and divisor. -/
def dirichletPhase (E : Set ℝ) (a mu : ι → ℝ) (t : ℝ) : ℝ≥0 := by
  classical
  exact if t ∈ E then 1/2 else if t ∈ ⋃ j, Ioo (a j) (mu j) then 1 else 0

theorem dirichletPhase_le_one (E : Set ℝ) (a mu : ι → ℝ) (t : ℝ) :
    dirichletPhase E a mu t ≤ 1 := by
  simp only [dirichletPhase]
  split_ifs <;> norm_num

theorem measurable_dirichletPhase [Countable ι] {E : Set ℝ} (hE : MeasurableSet E) (a mu : ι → ℝ) :
    Measurable (dirichletPhase E a mu) :=
  Measurable.ite hE measurable_const
    (Measurable.ite (MeasurableSet.iUnion fun j : ι =>
      (measurableSet_Ioo : MeasurableSet (Ioo (a j) (mu j)))) measurable_const measurable_const)

theorem dirichletPhase_eq_half {E : Set ℝ} {a mu : ι → ℝ} {t : ℝ} (ht : t ∈ E) :
    dirichletPhase E a mu t = 1/2 := by simp only [dirichletPhase, ite_eq_left ht]

theorem dirichletPhase_eq_one {E : Set ℝ} {a mu : ι → ℝ} {t : ℝ} (ht : t ∉ E)
    (hgap : ∃ j, t ∈ Ioo (a j) (mu j)) : dirichletPhase E a mu t = 1 := by
  simp only [dirichletPhase, ite_eq_right ht, ite_eq_left (mem_iUnion.mpr hgap)]

theorem dirichletPhase_eq_zero_of_neg {E : Set ℝ} {a mu : ι → ℝ}
    (hE : E ⊆ Ici 0) (ha : ∀ j, 0 ≤ a j) {t : ℝ} (ht : t<0) :
    dirichletPhase E a mu t = 0 := by
  have htE : t ∉ E := fun h => (hE h).not_gt ht
  have htgap : t ∉ ⋃ j, Ioo (a j) (mu j) := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact (ha j).trans_lt hj.1 |>.not_gt ht
  simp only [dirichletPhase, ite_eq_right htE, ite_eq_right htgap]

/-- This positive measure and its genuine analytic Krein exponential are
constructed from every closed-set/divisor input, before any spectral claim. -/
theorem dirichletPhaseMeasure_le_volume (E : Set ℝ) (a mu : ι → ℝ) :
    phaseMeasure (dirichletPhase E a mu) ≤ volume :=
  phaseMeasure_le_volume (dirichletPhase_le_one E a mu)

theorem differentiableOn_dirichletKreinFunction (E : Set ℝ) (a mu : ι → ℝ) :
    DifferentiableOn ℂ (kreinFunction (phaseMeasure (dirichletPhase E a mu)))
      UpperHalfPlane.upperHalfPlaneSet :=
  differentiableOn_kreinFunction (dirichletPhaseMeasure_le_volume E a mu)

theorem dirichletKreinFunction_im_nonneg (E : Set ℝ) (a mu : ι → ℝ)
    {z : ℂ} (hz : 0<z.im) :
    0 ≤ (kreinFunction (phaseMeasure (dirichletPhase E a mu)) z).im :=
  kreinFunction_im_nonneg (dirichletPhaseMeasure_le_volume E a mu) hz

#print axioms phaseMeasure_le_volume
#print axioms dirichletPhase_le_one
#print axioms measurable_dirichletPhase
#print axioms dirichletPhase_eq_half
#print axioms dirichletPhase_eq_one
#print axioms dirichletPhase_eq_zero_of_neg
#print axioms dirichletPhaseMeasure_le_volume
#print axioms differentiableOn_dirichletKreinFunction
#print axioms dirichletKreinFunction_im_nonneg

end Cantor.InverseSpectral.Realization
