module

public import Cantor.Operators.BoundedCoefficientHardy
public import Cantor.Operators.CayleyLocalBounds
public import Cantor.Operators.LocalizedSpectralAC

/-!
# Actual scalar PVM AC from a finite entire-coefficient Green decomposition

A genuine scalar disk Herglotz function is a finite sum of globally Hardy
functions with coefficients continuous on the actual finite complex energy
plane. Compact Cayley arcs give the needed local coefficient bounds. The
constructed radial measures, their actual weak limits, countable arc cover,
boundary Cayley transport and canonical spectral uniqueness prove AC of the
actual diagonal PVM. No representing measure is supplied to the final theorem.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Filter MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization
open scoped BigOperators ENNReal Topology InnerProductSpace

theorem restrict_iUnion_absolutelyContinuous
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {mu nu : Measure X} {O : ℕ → Set X} (hO : ∀ n, IsOpen (O n))
    (hAC : ∀ n, mu.restrict (O n) ≪ nu) : mu.restrict (⋃ n, O n) ≪ nu := by
  intro A hA
  rw [Measure.restrict_apply' (MeasurableSet.iUnion fun n => (hO n).measurableSet),inter_iUnion]
  apply measure_iUnion_null
  intro n
  have h := hAC n hA
  rwa [Measure.restrict_apply' (hO n).measurableSet] at h

theorem herglotz_off_one_ac_of_finite_cayley_coefficients
    {ι : Type*} [Fintype ι] {F : ℂ → ℂ} (G a : ι → ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ w ∈ ball (0:ℂ) 1, 0 ≤ (F w).re)
    (hG : ∀ i, DifferentiableOn ℂ (G i) (ball 0 1))
    (ha : ∀ i, Continuous (a i)) (C : ι → ℝ)
    (hGmoment : ∀ i r, 0 ≤ r → r < 1 →
      Real.circleAverage (fun w => ‖G i w‖^(4/3:ℝ)) 0 r ≤ C i)
    (hdecomp : ∀ w ∈ ball (0:ℂ) 1,
      F w=∑ i : ι, a i (cayleyFromDisk w)*G i w)
    {mu : FiniteMeasure Circle}
    (hrep : ∀ w ∈ ball (0:ℂ) 1,
      F w=(mu:Measure Circle).herglotzTransform w+(F 0).im*Complex.I) :
    (mu:Measure Circle).restrict ({1}:Set Circle)ᶜ ≪ normalizedCircleMeasure := by
  classical
  rw [← iUnion_cayleyArc_reciprocal]
  apply restrict_iUnion_absolutelyContinuous (fun n => isOpen_cayleyArc _)
  intro k
  let delta : ℝ := 1/((k:ℝ)+1)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  choose M hMpos hM using fun i => exists_bound_cayley_radial_coefficient (ha i) hdelta
  let K : ℝ≥0∞ := (Fintype.card ι:ℝ≥0∞)^(4/3-1:ℝ)*
    ∑ i : ι, (ENNReal.ofReal (M i))^(4/3:ℝ)*ENNReal.ofReal (C i)
  have hK : K ≠ ∞ := finite_rpow_moment_constant_ne_top
    (by norm_num : (1:ℝ) ≤ 4/3) M (fun i => ENNReal.ofReal (C i))
    (fun _ => ENNReal.ofReal_ne_top)
  apply herglotz_measure_restrict_absolutelyContinuous_of_local_moment
    hF hre (isOpen_cayleyArc delta) hK ?_ hrep
  have hGmeas (i : ι) (n : ℕ) :
      Measurable (fun z : Circle => ENNReal.ofReal ‖G i ((radialRadius n:ℂ)*z)‖) :=
    (continuous_radial_circle (hG i) (radialRadius_nonneg n)
      (radialRadius_lt_one n)).norm.measurable.ennreal_ofReal
  have hGbound (i : ι) (n : ℕ) :
      (∫⁻ z : Circle, (ENNReal.ofReal ‖G i ((radialRadius n:ℂ)*z)‖)^(4/3:ℝ)
        ∂normalizedCircleMeasure) ≤ ENNReal.ofReal (C i) := by
    rw [radial_norm_four_thirds_lintegral_eq (hG i)
      (radialRadius_nonneg n) (radialRadius_lt_one n)]
    exact ENNReal.ofReal_le_ofReal (hGmoment i _ (radialRadius_nonneg n) (radialRadius_lt_one n))
  intro n
  exact finite_sum_local_rpow_bound (isOpen_cayleyArc delta).measurableSet
    (by norm_num : (1:ℝ) ≤ 4/3)
    (fun j (z : Circle) => F ((radialRadius j:ℂ)*z))
    (fun i j z => a i (cayleyFromDisk ((radialRadius j:ℂ)*z)))
    (fun i j z => G i ((radialRadius j:ℂ)*z)) M (fun i => (hMpos i).le)
    (fun i => ENNReal.ofReal (C i)) hGmeas hGbound
    (fun i j z hz => hM i _ ⟨radialRadius_nonneg j,(radialRadius_lt_one j).le⟩ z hz.le)
    (fun j z _ => hdecomp _ (by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (radialRadius_nonneg j),Circle.norm_coe z,mul_one]
      exact radialRadius_lt_one j)) n

/-- Actual scalar spectral AC from the genuine finite Green expansion.
The circle representing measure is constructed by the canonical Herglotz
theorem and identified with the actual PVM after real-line transport. -/
theorem spectralPVM_diag_ac_of_finite_cayley_coefficients
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H)
    {ι : Type*} [Fintype ι] {F : ℂ → ℂ} (G a : ι → ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ w ∈ ball (0:ℂ) 1, 0 ≤ (F w).re)
    (hG : ∀ i, DifferentiableOn ℂ (G i) (ball 0 1))
    (ha : ∀ i, Continuous (a i)) (C : ι → ℝ)
    (hGmoment : ∀ i r, 0 ≤ r → r < 1 →
      Real.circleAverage (fun w => ‖G i w‖^(4/3:ℝ)) 0 r ≤ C i)
    (hdecomp : ∀ w ∈ ball (0:ℂ) 1,
      F w=∑ i : ι, a i (cayleyFromDisk w)*G i w)
    (hvalue : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F ((z-Complex.I)/(z+Complex.I))=Complex.I*⟪v,A.resolvent z v⟫_ℂ) :
    (A.spectralPVM hA).diag v ≪ (volume:Measure ℝ) := by
  obtain ⟨mu,hmu,hrep⟩ := exists_isFiniteMeasure_eq_herglotzTransform_add hF hre
  let : IsFiniteMeasure mu := hmu
  have hAC : mu.restrict ({1}:Set Circle)ᶜ ≪ normalizedCircleMeasure :=
    herglotz_off_one_ac_of_finite_cayley_coefficients G a hF hre hG ha C hGmoment hdecomp
      (mu := ⟨mu,hmu⟩) hrep
  exact spectralPVM_diag_ac_of_circle_off_one A hA v hAC hrep hvalue

end Cantor.Operators

#print axioms Cantor.Operators.restrict_iUnion_absolutelyContinuous
#print axioms Cantor.Operators.herglotz_off_one_ac_of_finite_cayley_coefficients
#print axioms Cantor.Operators.spectralPVM_diag_ac_of_finite_cayley_coefficients
