module

public import Cantor.ThinSpectrum.Inflation

/-! # The complete thin limit-periodic spectrum proposition

The actual periodic approximation theorem makes each quantitative cover
neighbourhood open dense in the complete limit-periodic space. Baire's
theorem selects a potential of arbitrarily small norm in their intersection.
Actual spectral stability and exact minimum normalization give the paper's
2 exp(-sqrt(T_n)) covers, with a single linear count constant for all n.

This is an alternative selection argument for the full Proposition 2.1;
its spectral approximation, normalization and final constants are all proved.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set Filter Cantor.Operators
open scoped BoundedContinuousFunction Topology

theorem exists_thin_limit_periodic_spectrum {alpha : ℝ} (halpha : 0 < alpha) :
    ∃ u : ℝ →ᵇ ℝ, Cantor.LimitPeriodic u ∧ ‖u‖ < alpha ∧
      IsLeast (schrodingerSpectrum u) 0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ → ℝ,
        Tendsto T atTop atTop ∧ ∀ n : ℕ, 0 < T n ∧ ∃ S : Finset ℝ,
          (S.card:ℝ) ≤ c*T n ∧ ∀ E∈schrodingerSpectrum u ∩ Icc 0 1, ∃ a∈S,
            E∈Icc a (a+2*Real.exp (-Real.sqrt (T n))) := by
  classical
  let r := min (alpha/4) (1/4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  obtain ⟨q,hqLP,hqnorm,hall⟩ := exists_small_limitPeriodic_with_covers (R := 3) (by norm_num) hr
  choose U T hgood hnear using hall
  have hqsmall : ‖q‖ < 1/4 := hqnorm.trans_le (min_le_right _ _)
  have hqalpha : ‖q‖ < alpha/4 := hqnorm.trans_le (min_le_left _ _)
  have hTlarge (n : ℕ) : (n:ℝ)+1 ≤ T n := (hgood n).1
  have hTpos (n : ℕ) : 0 < T n := by linarith [hTlarge n,Nat.cast_nonneg (α := ℝ) n]
  have hTlim : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hTlarge n]) tendsto_natCast_atTop_atTop
  have hUnorm (n : ℕ) : ‖U n‖ ≤ 1 := by
    have htriangle : ‖U n‖ ≤ ‖q‖+‖q-U n‖ := by
      calc
        ‖U n‖=‖q-(q-U n)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hcl := hnear n
    have hscale := coverScale_le_one (T n)
    linarith
  let c : ℝ := 3+(2/Real.pi)*Real.sqrt 5
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcoef (n : ℕ) : coverCoefficient 3 (U n) ≤ c := by
    have hsqrt : Real.sqrt (3+(‖U n‖+1)) ≤ Real.sqrt 5 :=
      Real.sqrt_le_sqrt (by linarith [hUnorm n])
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  refine ⟨normalizedPotential q,normalizedPotential_limitPeriodic hqLP,?_,
    normalizedPotential_spectral_min_zero q,c,hc,T,hTlim,fun n => ?_⟩
  · exact (normalizedPotential_norm_le q).trans_lt (by linarith)
  · obtain ⟨S,hS,hcover⟩ := (hgood n).2.2
    let F := S.image (fun a => a-coverScale (T n)/2-spectralMinimum q)
    have hFcard : (F.card:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast Finset.card_image_le
    have hcount : (S.card:ℝ) ≤ c*T n :=
      hS.trans (mul_le_mul_of_nonneg_right (hcoef n) (hTpos n).le)
    refine ⟨hTpos n,F,hFcard.trans hcount,fun E hE => ?_⟩
    obtain ⟨a,ha,hinterval⟩ := normalized_cover_inflation hqsmall.le (hnear n) S hcover E hE
    refine ⟨a-coverScale (T n)/2-spectralMinimum q,Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
    exact hinterval

#print axioms exists_thin_limit_periodic_spectrum

end Cantor.ThinSpectrum
