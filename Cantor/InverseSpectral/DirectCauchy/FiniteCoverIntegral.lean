module

public import Cantor.InverseSpectral.DirectCauchy.AnnularCarrierCover

/-! # Actual integral control from a constructed finite support cover

The covering property is used pointwise to dominate the function by
the finite sum of its literal ball indicators. Actual Bochner
integrability justifies every integral and the finite sum. This is the
elementary assembly step for the local harmonic-measure annular bounds.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped BigOperators

theorem integral_le_card_mul_of_finite_ball_cover {mu nu : Measure ℝ}
    {g : ℝ→ℝ} (hgm : Integrable g mu) (hgn : Integrable g nu) (hg0 : ∀x,0≤g x)
    {S : Set ℝ} (hzero : ∀x∉S,g x=0) (J : Finset ℝ) (r C : ℝ)
    (hcover : S⊆⋃a∈J,ball a r)
    (hlocal : ∀a∈J,(∫x in ball a r,g x∂mu)≤C*(∫x,g x∂nu)) :
    (∫x,g x∂mu)≤(J.card:ℝ)*C*(∫x,g x∂nu) := by
  classical
  have hpoint (x : ℝ) : g x≤∑a∈J,(ball a r).indicator g x := by
    by_cases hx : x∈S
    · obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hcover hx)
      calc
        g x=(ball a r).indicator g x := (indicator_of_mem hxa g).symm
        _≤∑b∈J,(ball b r).indicator g x :=
          Finset.single_le_sum (f:=fun b => (ball b r).indicator g x)
            (fun b hb => indicator_nonneg (s:=ball b r) (f:=g) (fun t _ => hg0 t) x) ha
    · rw [hzero x hx]
      exact Finset.sum_nonneg (fun a ha => indicator_nonneg (fun _ _ => hg0 _) _)
  have hsum : Integrable (fun x => ∑a∈J,(ball a r).indicator g x) mu :=
    integrable_finsetSum J (fun a _ => hgm.indicator measurableSet_ball)
  calc
    (∫x,g x∂mu)≤∫x,(∑a∈J,(ball a r).indicator g x)∂mu :=
      integral_mono hgm hsum hpoint
    _=∑a∈J,∫x in ball a r,g x∂mu := by
      rw [integral_finsetSum _ (fun a _ => hgm.indicator measurableSet_ball)]
      simp only [integral_indicator measurableSet_ball]
    _≤∑a∈J,C*(∫x,g x∂nu) := Finset.sum_le_sum hlocal
    _=(J.card:ℝ)*C*(∫x,g x∂nu) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

#print axioms integral_le_card_mul_of_finite_ball_cover

end Cantor.InverseSpectral.DirectCauchy
