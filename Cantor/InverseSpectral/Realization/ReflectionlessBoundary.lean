module

public import Cantor.InverseSpectral.Realization.PickBoundary

/-!
# Genuine reflectionless boundary data of the constructed Krein function

Finite full-function boundary values are proved using bounded reciprocals
and boundary uniqueness. Together with the actual logarithmic phase limit,
this proves that the constructed Herglotz function has purely imaginary
boundary values on the proposed spectral set, almost everywhere.

This is the analytic reflectionless boundary condition. It does not identify
the function as a Schrödinger resolvent and does not assert pure absolute
continuity of its representing measure from a.e. boundary data alone.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology

theorem exists_ae_reflectionless_dirichletKrein_boundary {ι : Type*} [Countable ι]
    {E : Set ℝ} (hE : MeasurableSet E) (a mu : ι → ℝ) :
    ∃ b : ℝ → ℂ, Measurable b ∧ ∀ᵐ x : ℝ ∂volume,
      (∀ alpha : ℝ, Tendsto (kreinFunction (phaseMeasure (dirichletPhase E a mu)))
        (nontangentialFilter alpha x) (𝓝 (b x))) ∧
      0 ≤ (b x).im ∧ (x∈E → (b x).re=0) := by
  obtain ⟨b,hmeas,hboundary⟩ := exists_measurable_ae_pick_boundary
    (differentiableOn_dirichletKreinFunction E a mu)
    (fun _ hz => dirichletKreinFunction_im_nonneg E a mu hz)
  refine ⟨b,hmeas,?_⟩
  filter_upwards [hboundary, ae_tendsto_dirichletKreinLogarithm_im hE a mu] with x hx hphase
  have hvertical := tendsto_vertical_of_tendsto_nontangentialFilter zero_lt_one (hx 1)
  refine ⟨hx, ?_, ?_⟩
  · have himlim := Complex.continuous_im.continuousAt.tendsto.comp hvertical
    apply ge_of_tendsto himlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact dirichletKreinFunction_im_nonneg E a mu (by simpa using hy)
  · intro hxE
    have hcos : Tendsto (fun y : ℝ => Real.cos
        (kreinLogarithm (phaseMeasure (dirichletPhase E a mu)) ((x : ℂ)+y*I)).im)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.cos_pi_div_two] using
        Real.continuous_cos.continuousAt.tendsto.comp (hphase hxE)
    have hnorm := tendsto_norm.comp hvertical
    have hrealzero : Tendsto (fun y : ℝ =>
        (kreinFunction (phaseMeasure (dirichletPhase E a mu)) ((x : ℂ)+y*I)).re)
        (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun y : ℝ =>
          (kreinFunction (phaseMeasure (dirichletPhase E a mu)) ((x : ℂ)+y*I)).re) =
          fun y : ℝ => ‖kreinFunction (phaseMeasure (dirichletPhase E a mu)) ((x : ℂ)+y*I)‖*
            Real.cos (kreinLogarithm (phaseMeasure (dirichletPhase E a mu)) ((x : ℂ)+y*I)).im := by
        funext y
        simp only [kreinFunction, Complex.exp_re, Complex.norm_exp]
      rw [heq]
      simpa only [Function.comp_def, mul_zero] using hnorm.mul hcos
    exact tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp hvertical) hrealzero

#print axioms exists_ae_reflectionless_dirichletKrein_boundary

end Cantor.InverseSpectral.Realization
