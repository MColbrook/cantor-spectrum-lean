module

public import Cantor.Operators.UniformResolvent
public import Cantor.Operators.SpectralACDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Actual spectral AC for uniform limits with uniform local Hardy moments

The uniform potential limit gives convergence of the actual scalar resolvent
functions. Genuine Fatou preserves the supplied quantitative local 4/3 bounds.
The actual Herglotz/PVM identification and L² density then prove pure AC for
the limit. AC of the approximants alone is never used as a limit principle.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Filter MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization
open scoped BoundedContinuousFunction ENNReal Topology

theorem lintegral_rpow_norm_le_of_pointwise_tendsto
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {F : X → ℂ} {Fseq : ℕ → X → ℂ} {p : ℝ} {C : ℝ≥0∞}
    (hseq : ∀ n, Measurable (Fseq n))
    (hlim : ∀ x, Tendsto (fun n => Fseq n x) atTop (𝓝 (F x)))
    (hbound : ∀ n, (∫⁻ x, (ENNReal.ofReal ‖Fseq n x‖)^p ∂mu)≤C) :
    (∫⁻ x, (ENNReal.ofReal ‖F x‖)^p ∂mu)≤C := by
  have hmeas (n : ℕ) : Measurable (fun x => (ENNReal.ofReal ‖Fseq n x‖)^p) :=
    ENNReal.continuous_rpow_const.measurable.comp ((hseq n).norm.ennreal_ofReal)
  have hpoint (x : X) : Tendsto (fun n => (ENNReal.ofReal ‖Fseq n x‖)^p) atTop
      (𝓝 ((ENNReal.ofReal ‖F x‖)^p)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp (hlim x).norm)
  calc
    _ = ∫⁻ x, atTop.liminf (fun n => (ENNReal.ofReal ‖Fseq n x‖)^p) ∂mu := by
      apply lintegral_congr_ae
      exact Eventually.of_forall fun x => (hpoint x).liminf_eq.symm
    _ ≤ atTop.liminf (fun n => ∫⁻ x, (ENNReal.ofReal ‖Fseq n x‖)^p ∂mu) :=
      lintegral_liminf_le hmeas
    _ ≤ C := by
      have hb : ∀ᶠ n in (atTop : Filter ℕ),
          (∫⁻ x, (ENNReal.ofReal ‖Fseq n x‖)^p ∂mu)≤C := Eventually.of_forall hbound
      simpa only [liminf_const] using (liminf_le_liminf hb)

theorem spectralPVM_diag_ac_of_local_radial_moments
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H) (C : ℕ → ℝ≥0∞)
    (hC : ∀ k, C k≠∞)
    (hbound : ∀ k n : ℕ,
      (∫⁻ z : Circle in cayleyArc (1/((k:ℝ)+1)),
        (ENNReal.ofReal ‖scalarResolventDisk A hA v ((radialRadius n:ℂ)*z)‖)^(4/3:ℝ)
          ∂normalizedCircleMeasure)≤C k) :
    (A.spectralPVM hA).diag v ≪ (volume:Measure ℝ) := by
  obtain ⟨mu,hmu,hrep⟩ := exists_isFiniteMeasure_eq_herglotzTransform_add
    (scalarResolventDisk_differentiableOn A hA v) (scalarResolventDisk_re_nonneg A hA v)
  let : IsFiniteMeasure mu := hmu
  have hAC : mu.restrict ({1}:Set Circle)ᶜ ≪ normalizedCircleMeasure := by
    rw [← iUnion_cayleyArc_reciprocal]
    apply restrict_iUnion_absolutelyContinuous (fun k => isOpen_cayleyArc _)
    intro k
    exact herglotz_measure_restrict_absolutelyContinuous_of_local_moment
      (scalarResolventDisk_differentiableOn A hA v) (scalarResolventDisk_re_nonneg A hA v)
      (isOpen_cayleyArc _) (hC k) (hbound k) (mu := ⟨mu,hmu⟩) hrep
  exact spectralPVM_diag_ac_of_circle_off_one A hA v hAC hrep (scalarResolventDisk_value A hA v)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem spectralPVM_diag_ac_of_uniform_limit_local_moments
    {V : E →ᵇ ℝ} {W : ℕ → E →ᵇ ℝ} (hlim : Tendsto W atTop (𝓝 V))
    (v : L2Space E) (C : ℕ → ℝ≥0∞) (hC : ∀ k, C k≠∞)
    (hbound : ∀ k N n : ℕ,
      (∫⁻ z : Circle in cayleyArc (1/((k:ℝ)+1)),
        (ENNReal.ofReal ‖scalarResolventDisk (schrodinger (W N))
          (schrodinger_isSelfAdjoint E (W N)) v ((radialRadius n:ℂ)*z)‖)^(4/3:ℝ)
            ∂normalizedCircleMeasure)≤C k) :
    schrodingerSpectralMeasure V v ≪ (volume:Measure ℝ) := by
  apply spectralPVM_diag_ac_of_local_radial_moments (schrodinger V)
    (schrodinger_isSelfAdjoint E V) v C hC
  intro k n
  apply lintegral_rpow_norm_le_of_pointwise_tendsto
    (fun N => (continuous_radial_circle
      (scalarResolventDisk_differentiableOn (schrodinger (W N))
        (schrodinger_isSelfAdjoint E (W N)) v)
      (radialRadius_nonneg n) (radialRadius_lt_one n)).measurable) ?_
    (fun N => hbound k N n)
  intro z
  apply tendsto_scalarResolventDisk E hlim v
  rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (radialRadius_nonneg n),Circle.norm_coe z,mul_one]
  exact radialRadius_lt_one n

theorem schrodinger_pureAC_of_uniform_limit_local_moments
    {V : E →ᵇ ℝ} {W : ℕ → E →ᵇ ℝ} (hlim : Tendsto W atTop (𝓝 V))
    (hbound : ∀ f : E → ℂ, Continuous f → HasCompactSupport f →
      ∀ fL : L2Space E, fL =ᵐ[volume] f → ∃ C : ℕ → ℝ≥0∞,
        (∀ k, C k≠∞) ∧ ∀ k N n : ℕ,
          (∫⁻ z : Circle in cayleyArc (1/((k:ℝ)+1)),
            (ENNReal.ofReal ‖scalarResolventDisk (schrodinger (W N))
              (schrodinger_isSelfAdjoint E (W N)) fL ((radialRadius n:ℂ)*z)‖)^(4/3:ℝ)
                ∂normalizedCircleMeasure)≤C k) :
    HasPurelyAbsolutelyContinuousSpectrum V := by
  apply schrodinger_pureAC_of_continuous_compact_forcing E V
  intro f hf hfs fL hfae
  obtain ⟨C,hC,hCb⟩ := hbound f hf hfs fL hfae
  exact spectralPVM_diag_ac_of_uniform_limit_local_moments E hlim fL C hC hCb

end Cantor.Operators

#print axioms Cantor.Operators.lintegral_rpow_norm_le_of_pointwise_tendsto
#print axioms Cantor.Operators.spectralPVM_diag_ac_of_local_radial_moments
#print axioms Cantor.Operators.spectralPVM_diag_ac_of_uniform_limit_local_moments
#print axioms Cantor.Operators.schrodinger_pureAC_of_uniform_limit_local_moments
