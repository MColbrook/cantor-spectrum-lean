module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyGreenAnnulus

/-! # Actual annular Green sources have a universal two-pole bound

The integrable scalar source is supported in the fixed physical annulus.
The actual Green annulus comparison bounds its integral by its genuine
L¹ mass times the two reference Green values. No source representation or
integrability of the Green kernel product is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set Filter MeasureTheory TauCeti InnerProductSpace
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem exists_uniform_denjoy_green_source_bound :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, ∀hK : IsClosed K,
      (∀ξ ∈ frontier (denjoyBallDomain K hK 8 : Set ℂ), ∃w : ℂ → ℝ,
        IsBarrier (denjoyBallDomain K hK 8 : Set ℂ) ξ w) →
      ∀p ∈ denjoyBallDomain K hK 8, ‖p‖ ≤ (1/8 : ℝ) →
      ∀f : ℂ → ℝ, Integrable f →
        (∀t, f t ≠ 0 → 1 ≤ ‖t‖ ∧ ‖t‖ ≤ 2) →
        ‖∫t in denjoyBallDomain K hK 8, perronGreen (denjoyBallDomain K hK 8) p t * f t‖ ≤
          C*(perronGreen (denjoyBallDomain K hK 8) (2*I) p +
            perronGreen (denjoyBallDomain K hK 8) (-2*I) p) * ∫t, |f t| := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_denjoy_green_annulus_comparison
  refine ⟨C,hC,?_⟩
  intro K hK hreg p hp hpn f hf hs
  let Ω := denjoyBallDomain K hK 8
  let P : ℝ := C*(perronGreen Ω (2*I) p+perronGreen Ω (-2*I) p)
  have hb : IsBounded (Ω : Set ℂ) := isBounded_ball.subset sdiff_subset
  have hcl : closure (Ω : Set ℂ)=closedBall (0 : ℂ) 8 :=
    closure_denjoyBallDomain K hK (by norm_num)
  have hgn (t : ℂ) (ht1 : 1 ≤ ‖t‖) (ht2 : ‖t‖ ≤ 2) : 0 ≤ perronGreen Ω p t := by
    apply perronGreen_nonneg_of_mem_closure Ω.isOpen hb hp
    · rw [hcl,mem_closedBall_zero_iff]; linarith
    · intro heq; rw [heq] at ht1; linarith
  have hP : 0 ≤ P :=
    (hgn I (by norm_num) (by norm_num)).trans (hbound K hK hreg p hp hpn I (by norm_num) (by norm_num))
  have hnorm (t : ℂ) : ‖perronGreen Ω p t*f t‖ ≤ P*|f t| := by
    by_cases hft : f t=0
    · simp [hft]
    have ht := hs t hft
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hgn t ht.1 ht.2),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound K hK hreg p hp hpn t ht.1 ht.2) (abs_nonneg _)
  calc
    _ ≤ ∫t in Ω, P*|f t| :=
      norm_integral_le_of_norm_le (hf.abs.restrict.const_mul P) (Eventually.of_forall hnorm)
    _ = P*∫t in Ω, |f t| := integral_const_mul _ _
    _ ≤ P*∫t, |f t| := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hf.abs (Eventually.of_forall (fun t => abs_nonneg (f t)))) hP

#print axioms exists_uniform_denjoy_green_source_bound

end Cantor.InverseSpectral.DirectCauchy
