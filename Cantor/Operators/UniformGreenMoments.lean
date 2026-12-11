module

public import Cantor.Operators.UniformSpectralAC

/-!
# Uniform finite Green expansions give actual AC of the limit

Reference radial 4/3 moments are uniform over the approximants. Coefficients
are uniformly bounded on each complex-energy ball; they need not be bounded
globally. Cayley compactness yields a uniform local moment bound on every
arc away from 1. The actual resolvent-limit/PVM theorem then proves AC of
the limiting diagonal spectral measure.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Filter MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization
open scoped BoundedContinuousFunction ENNReal Topology InnerProductSpace

theorem finite_cayley_local_moments_of_uniform_coefficients
    {ι : Type*} [Fintype ι] (F : ℕ → ℂ → ℂ) (G a : ℕ → ι → ℂ → ℂ)
    (hG : ∀ N i, DifferentiableOn ℂ (G N i) (ball 0 1)) (C : ι → ℝ)
    (hGmoment : ∀ N i r, 0≤r → r<1 →
      Real.circleAverage (fun w => ‖G N i w‖^(4/3:ℝ)) 0 r≤C i)
    (hcoeff : ∀ R>0, ∃ M : ι → ℝ, (∀ i, 0≤M i) ∧
      ∀ N i z, ‖z‖≤R → ‖a N i z‖≤M i)
    (hdecomp : ∀ N w, w∈ball (0:ℂ) 1 →
      F N w=∑ i : ι, a N i (cayleyFromDisk w)*G N i w) :
    ∀ k : ℕ, ∃ K : ℝ≥0∞, K≠∞ ∧ ∀ N n : ℕ,
      (∫⁻ z : Circle in cayleyArc (1/((k:ℝ)+1)),
        (ENNReal.ofReal ‖F N ((radialRadius n:ℂ)*z)‖)^(4/3:ℝ)
          ∂normalizedCircleMeasure)≤K := by
  classical
  intro k
  let delta : ℝ := 1/((k:ℝ)+1)
  have hdelta : 0<delta := by dsimp only [delta]; positivity
  obtain ⟨R,hR,hRb⟩ := exists_bound_cayley_radial_coefficient
    (a := fun z : ℂ => z) continuous_id hdelta
  obtain ⟨M,hM,hMb⟩ := hcoeff R hR
  let K : ℝ≥0∞ := (Fintype.card ι:ℝ≥0∞)^(4/3-1:ℝ)*
    ∑ i : ι, (ENNReal.ofReal (M i))^(4/3:ℝ)*ENNReal.ofReal (C i)
  refine ⟨K,finite_rpow_moment_constant_ne_top
    (by norm_num : (1:ℝ)≤4/3) M (fun i => ENNReal.ofReal (C i))
    (fun _ => ENNReal.ofReal_ne_top),?_⟩
  intro N n
  have hGmeas (i : ι) (j : ℕ) :
      Measurable (fun z : Circle => ENNReal.ofReal ‖G N i ((radialRadius j:ℂ)*z)‖) :=
    (continuous_radial_circle (hG N i) (radialRadius_nonneg j)
      (radialRadius_lt_one j)).norm.measurable.ennreal_ofReal
  have hGbound (i : ι) (j : ℕ) :
      (∫⁻ z : Circle, (ENNReal.ofReal ‖G N i ((radialRadius j:ℂ)*z)‖)^(4/3:ℝ)
        ∂normalizedCircleMeasure)≤ENNReal.ofReal (C i) := by
    rw [radial_norm_four_thirds_lintegral_eq (hG N i)
      (radialRadius_nonneg j) (radialRadius_lt_one j)]
    exact ENNReal.ofReal_le_ofReal (hGmoment N i _
      (radialRadius_nonneg j) (radialRadius_lt_one j))
  exact finite_sum_local_rpow_bound (isOpen_cayleyArc delta).measurableSet
    (by norm_num : (1:ℝ)≤4/3)
    (fun j (z : Circle) => F N ((radialRadius j:ℂ)*z))
    (fun i j z => a N i (cayleyFromDisk ((radialRadius j:ℂ)*z)))
    (fun i j z => G N i ((radialRadius j:ℂ)*z)) M hM
    (fun i => ENNReal.ofReal (C i)) hGmeas hGbound
    (fun i j z hz => hMb N i _
      ((hRb _ ⟨radialRadius_nonneg j,(radialRadius_lt_one j).le⟩ z hz.le)))
    (fun j z _ => hdecomp N _ (by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (radialRadius_nonneg j),Circle.norm_coe z,mul_one]
      exact radialRadius_lt_one j)) n

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem spectralPVM_diag_ac_of_uniform_limit_Green_expansions
    {V : E →ᵇ ℝ} {W : ℕ → E →ᵇ ℝ} (hlim : Tendsto W atTop (𝓝 V))
    (v : L2Space E) {ι : Type*} [Fintype ι] (G a : ℕ → ι → ℂ → ℂ)
    (hG : ∀ N i, DifferentiableOn ℂ (G N i) (ball 0 1)) (C : ι → ℝ)
    (hGmoment : ∀ N i r, 0≤r → r<1 →
      Real.circleAverage (fun w => ‖G N i w‖^(4/3:ℝ)) 0 r≤C i)
    (hcoeff : ∀ R>0, ∃ M : ι → ℝ, (∀ i, 0≤M i) ∧
      ∀ N i z, ‖z‖≤R → ‖a N i z‖≤M i)
    (hdecomp : ∀ N z, z∈UpperHalfPlane.upperHalfPlaneSet →
      -⟪v,(schrodinger (W N)).resolvent z v⟫_ℂ=
        ∑ i : ι, a N i z*G N i ((z-Complex.I)/(z+Complex.I))) :
    schrodingerSpectralMeasure V v ≪ (volume:Measure ℝ) := by
  have hrotbound : ∀ R>0, ∃ M : ι → ℝ, (∀ i, 0≤M i) ∧
      ∀ N i z, ‖z‖≤R → ‖-Complex.I*a N i z‖≤M i := by
    intro R hR
    obtain ⟨M,hM,hMb⟩ := hcoeff R hR
    refine ⟨M,hM,?_⟩
    intro N i z hz
    simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul] using hMb N i z hz
  have hdisk (N : ℕ) (w : ℂ) (hw : w∈ball (0:ℂ) 1) :
      scalarResolventDisk (schrodinger (W N)) (schrodinger_isSelfAdjoint E (W N)) v w=
        ∑ i : ι, (-Complex.I*a N i (cayleyFromDisk w))*G N i w := by
    have hz : cayleyFromDisk w∈UpperHalfPlane.upperHalfPlaneSet :=
      bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
    have hw1 : w≠1 := by rintro rfl; simp at hw
    have hinv : (cayleyFromDisk w-Complex.I)/(cayleyFromDisk w+Complex.I)=w :=
      sub_I_div_add_I_I_mul_one_add_div_one_sub hw1
    have h := hdecomp N _ hz
    rw [hinv] at h
    rw [scalarResolventDisk,← (schrodinger_isSelfAdjoint E (W N)).neg_inner_resolvent_apply_eq_resolventTransform
      ((schrodinger_isSelfAdjoint E (W N)).mem_resolventSet_of_im_ne_zero (ne_of_gt hz)) v,
      h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  choose K hK hKb using finite_cayley_local_moments_of_uniform_coefficients
    (fun N => scalarResolventDisk (schrodinger (W N)) (schrodinger_isSelfAdjoint E (W N)) v)
    G (fun N i z => -Complex.I*a N i z) hG C hGmoment hrotbound hdisk
  exact spectralPVM_diag_ac_of_uniform_limit_local_moments E hlim v K hK hKb

end Cantor.Operators

#print axioms Cantor.Operators.finite_cayley_local_moments_of_uniform_coefficients
#print axioms Cantor.Operators.spectralPVM_diag_ac_of_uniform_limit_Green_expansions
