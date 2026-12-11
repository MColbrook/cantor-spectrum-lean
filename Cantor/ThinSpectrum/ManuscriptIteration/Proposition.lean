module

public import Cantor.ThinSpectrum.ManuscriptIteration.SpectralCover

/-! # Proposition 2.1 from the manuscript's literal recursive sequence

The q_n, T_n and e_n are exactly the constructed manuscript recursion.
Its actual measure bounds give finite periodic covers, and its proved
strict tails give the actual spectral inflation. Actual attained-minimum
normalization preserves LP and gives minimum zero. This alternative to
the earlier Baire proof also certifies the manuscript's own intermediates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.ThinSpectrum.ManuscriptIteration

open Set Filter MeasureTheory Cantor.Operators
open scoped Topology BoundedContinuousFunction

theorem exists_thin_spectrum_from_literal_iteration {alpha : ℝ} (halpha : 0<alpha) :
    ∃u : ℝ→ᵇℝ,Cantor.LimitPeriodic u ∧ ‖u‖<alpha ∧
      IsLeast (schrodingerSpectrum u) 0 ∧ ∃c : ℝ,0<c ∧ ∃T : ℕ→ℝ,
        Tendsto T atTop atTop ∧ ∀n : ℕ,0<T n ∧ ∃S : Finset ℝ,
          (S.card : ℝ)≤c*T n ∧ ∀E∈schrodingerSpectrum u∩Icc 0 1,∃s∈S,
            E∈Icc s (s+2*Real.exp (-Real.sqrt (T n))) := by
  classical
  let a : ℝ := initialBudget alpha
  have ha : 0<a := initialBudget_pos halpha
  let q := limitPotential a ha
  let T : ℕ→ℝ := fun n=>(sequence a ha (n+1)).period
  let U : ℕ→(ℝ→ᵇℝ) := fun n=>(sequence a ha (n+1)).potential
  have hq : ‖q‖<a := limitPotential_norm_lt a ha
  have hqa : ‖q‖<alpha/3 := hq.trans_le (min_le_left _ _)
  have hqsmall : ‖q‖<1/4 := hq.trans_le (min_le_right _ _)
  have hTpos (n : ℕ) : 0<T n := (sequence a ha (n+1)).period_pos
  have hTlarge (n : ℕ) : 1≤T n := by
    have hh := period_ge_index_add_one a ha (n+1)
    change 1≤(sequence a ha (n+1)).period
    linarith [Nat.cast_nonneg (α := ℝ) (n+1)]
  have hTlim : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n=>by
      have hh := period_ge_index_add_one a ha (n+1)
      change (n : ℝ)≤(sequence a ha (n+1)).period
      push_cast at hh
      linarith) tendsto_natCast_atTop_atTop
  have hnear (n : ℕ) : ‖q-U n‖<coverScale (T n)/2 :=
    (norm_limit_sub_lt a ha (n+1)).trans_le (error_scale_bound a ha n)
  have hUnorm (n : ℕ) : ‖U n‖≤1 := by
    have htri : ‖U n‖≤‖q‖+‖q-U n‖ := by
      calc
        _=‖q-(q-U n)‖ := by congr 1;abel
        _≤_ := norm_sub_le _ _
    have hn := hnear n
    have hd := coverScale_le_one (T n)
    linarith
  let c : ℝ := 3+(2/Real.pi)*Real.sqrt 5
  have hc : 0<c := by dsimp only [c];positivity
  refine ⟨normalizedPotential q,normalizedPotential_limitPeriodic (limitPotential_limitPeriodic a ha),
    (normalizedPotential_norm_le q).trans_lt (by linarith),
    normalizedPotential_spectral_min_zero q,c,hc,T,hTlim,fun n=>?_⟩
  obtain ⟨S,hS,hcover⟩ := periodic_cover_of_spectral_measure (U n) (hTpos n)
    (sequence a ha (n+1)).periodic (by norm_num : (0 : ℝ)≤3)
    (Real.exp_pos _).le (sequence_increment_and_spectral_bound a ha n).2
  have hcoef : 0≤(2*T n)/Real.pi :=
    div_nonneg (mul_nonneg (by norm_num) (hTpos n).le) Real.pi_pos.le
  have hsqrt : Real.sqrt (3+‖U n‖)≤Real.sqrt 5 := Real.sqrt_le_sqrt (by linarith [hUnorm n])
  have hcount : (S.card : ℝ)≤c*T n := by
    have hthree : (3 : ℝ)≤3*T n := by linarith [hTlarge n]
    calc
      _≤3+((2*T n)/Real.pi)*Real.sqrt (3+‖U n‖) := hS
      _≤3+((2*T n)/Real.pi)*Real.sqrt 5 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt hcoef)
      _≤3*T n+((2*T n)/Real.pi)*Real.sqrt 5 := by
        simpa only [add_comm] using!
          (add_le_add_right hthree (((2*T n)/Real.pi)*Real.sqrt 5))
      _=c*T n := by dsimp only [c];ring
  let F := S.image (fun s=>s-coverScale (T n)/2-spectralMinimum q)
  have hFcount : (F.card : ℝ)≤(S.card : ℝ) := by exact_mod_cast Finset.card_image_le
  refine ⟨hTpos n,F,hFcount.trans hcount,fun E hE=>?_⟩
  obtain ⟨s,hs,hinterval⟩ := normalized_cover_inflation_half hqsmall.le (hnear n) S hcover E hE
  exact ⟨s-coverScale (T n)/2-spectralMinimum q,Finset.mem_image.mpr ⟨s,hs,rfl⟩,hinterval⟩

#print axioms exists_thin_spectrum_from_literal_iteration

end Cantor.ThinSpectrum.ManuscriptIteration
