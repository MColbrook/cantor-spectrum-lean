module

public import Cantor.ThinSpectrum.LPCompletion
public import Cantor.ThinSpectrum.ThinPeriodicApproximation

/-! # Open spectral-cover neighbourhoods in the complete limit-periodic space

A good periodic point has an actual whole-line spectral interval cover at
the exact exp(-sqrt(T)) scale. Its open neighbourhood uses the genuine BCF
norm and radius exp(-sqrt(T))/4. Count coefficients depend only on the
periodic point's actual norm, allowing a uniform bound after selection.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set Filter Cantor.Operators
open scoped BoundedContinuousFunction Topology

def coverScale (T : ℝ) : ℝ := Real.exp (-Real.sqrt T)

theorem coverScale_pos (T : ℝ) : 0 < coverScale T := Real.exp_pos _

theorem coverScale_le_one (T : ℝ) : coverScale T ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg T))

def coverCoefficient (R : ℝ) (U : ℝ →ᵇ ℝ) : ℝ :=
  3+(2/Real.pi)*Real.sqrt (R+(‖U‖+1))

def GoodPeriodicCover (R : ℝ) (n : ℕ) (U : ℝ →ᵇ ℝ) (T : ℝ) : Prop :=
  (n:ℝ)+1 ≤ T ∧ Function.Periodic (U:ℝ→ℝ) T ∧ ∃ S : Finset ℝ,
    (S.card:ℝ) ≤ coverCoefficient R U*T ∧
      ∀ E∈schrodingerSpectrum U ∩ Icc (-R) R, ∃ a∈S, E∈Icc a (a+coverScale T)

def coverNeighborhood (R : ℝ) (n : ℕ) : Set LPCompletion :=
  {V | ∃ U : ℝ →ᵇ ℝ, ∃ T : ℝ, GoodPeriodicCover R n U T ∧ ‖V.val-U‖ < coverScale T/4}

theorem isOpen_coverNeighborhood (R : ℝ) (n : ℕ) : IsOpen (coverNeighborhood R n) := by
  unfold coverNeighborhood
  simp_rw [ofPred_exists]
  apply isOpen_iUnion
  intro U
  apply isOpen_iUnion
  intro T
  by_cases h : GoodPeriodicCover R n U T
  · simp only [h,true_and]
    exact isOpen_lt ((continuous_subtypeVal.sub continuous_const).norm) continuous_const
  · simp only [h,false_and,ofPred_false]
    exact isOpen_empty

theorem goodPeriodicCover_of_periodic_cover {R epsilon T : ℝ} {n : ℕ}
    {V U : ℝ →ᵇ ℝ} (hepsilon : epsilon ≤ 1/2) (hT : (n:ℝ)+1 ≤ T)
    (hper : Function.Periodic (U:ℝ→ℝ) T) (hclose : ‖U-V‖ < epsilon)
    (S : Finset ℝ) (hcard : (S.card:ℝ) ≤ spectralCoverCoefficient V R epsilon*T)
    (hcover : ∀ E∈schrodingerSpectrum U ∩ Icc (-R) R, ∃ a∈S,
      E∈Icc a (a+Real.exp (-Real.sqrt T))) : GoodPeriodicCover R n U T := by
  have hnorm : ‖V‖ ≤ ‖U‖+‖U-V‖ := by
    calc
      ‖V‖=‖U-(U-V)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hsqrt : Real.sqrt (R+(‖V‖+epsilon)) ≤ Real.sqrt (R+(‖U‖+1)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hcoef : spectralCoverCoefficient V R epsilon ≤ coverCoefficient R U :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hTpos : 0 < T := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨hT,hper,S,hcard.trans (mul_le_mul_of_nonneg_right hcoef hTpos.le),hcover⟩

theorem dense_coverNeighborhood {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    Dense (coverNeighborhood R n) := by
  apply Metric.dense_iff.mpr
  intro V eta heta
  obtain ⟨W,hW,hWV⟩ := exists_periodic_approx_of_mem_completion V
    (show 0 < eta/2 by linarith)
  obtain ⟨T0,hT0,hWper⟩ := hW
  let epsilon := min (eta/2) (1/4)
  have hepsilon : 0 < epsilon := lt_min (by linarith) (by norm_num)
  have hepshalf : epsilon ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨N,hN,hlarge,U,hUper,hUW,S,hcard,hcover⟩ :=
    exists_large_periodic_cover W hT0 hWper hepsilon hR ((n:ℝ)+1)
  let T := (N:ℝ)*T0
  have hT : 0 < T := mul_pos (by exact_mod_cast hN) hT0
  have hgood := goodPeriodicCover_of_periodic_cover hepshalf hlarge hUper hUW S hcard hcover
  let U' : LPCompletion := ⟨U,subset_closure ⟨T,hT,hUper⟩⟩
  refine ⟨U',?_,?_⟩
  · have hnear : ‖U-V.val‖ < eta := by
      calc
        ‖U-V.val‖=‖(U-W)+(W-V.val)‖ := by congr 1; abel
        _ ≤ ‖U-W‖+‖W-V.val‖ := norm_add_le _ _
        _ < eta := by linarith [min_le_left (eta/2) (1/4)]
    rw [Metric.mem_ball]
    change dist U V.val < eta
    simpa only [dist_eq_norm] using hnear
  · refine ⟨U,T,hgood,?_⟩
    change ‖U-U‖ < coverScale T/4
    rw [sub_self,norm_zero]
    exact div_pos (coverScale_pos T) (by norm_num)

theorem exists_small_limitPeriodic_with_covers {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ V : ℝ →ᵇ ℝ, Cantor.LimitPeriodic V ∧ ‖V‖ < r ∧
      ∀ n : ℕ, ∃ U : ℝ →ᵇ ℝ, ∃ T : ℝ,
        GoodPeriodicCover R n U T ∧ ‖V-U‖ < coverScale T/4 := by
  obtain ⟨V,hV,hG⟩ := exists_small_completion_mem_iInter
    (isOpen_coverNeighborhood R) (dense_coverNeighborhood hR) hr
  exact ⟨V.val,(mem_closure_periodic_iff_limitPeriodic V.val).mp V.property,hV,hG⟩

#print axioms isOpen_coverNeighborhood
#print axioms goodPeriodicCover_of_periodic_cover
#print axioms dense_coverNeighborhood
#print axioms exists_small_limitPeriodic_with_covers

end Cantor.ThinSpectrum
