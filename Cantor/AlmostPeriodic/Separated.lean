module

public import Cantor.AlmostPeriodic
public import Cantor.Constants

/-!
# Separated-coordinate almost-periodic potentials

Every input function has the actual Bohr almost-periodicity property on ℝ.
The output is an actual bounded continuous potential on Euclidean ℝ^d with its
ℓ² norm. Cartesian products of coordinate almost periods give relatively dense
almost periods of the potential. All uniform inequalities retain strictness.
-/

@[expose] public section

namespace Cantor

open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction

/-- Pull back a one-dimensional potential along a coordinate projection. -/
noncomputable def coordinatePullback {d : ℕ} (i : Fin d) (f : ℝ →ᵇ ℝ) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
  f.compContinuous ⟨fun x => x i, PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i⟩

@[simp] theorem coordinatePullback_apply {d : ℕ} (i : Fin d) (f : ℝ →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coordinatePullback i f x = f (x i) := rfl

/-- Actual sum of potentials in separate coordinates. -/
noncomputable def separatedCoordinateSum {d : ℕ} (f : Fin d → ℝ →ᵇ ℝ) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℝ := ∑ i, coordinatePullback i (f i)

@[simp] theorem separatedCoordinateSum_apply {d : ℕ} (f : Fin d → ℝ →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : separatedCoordinateSum f x = ∑ i, f i (x i) := by
  simp [separatedCoordinateSum]

theorem norm_coordinatePullback_le {d : ℕ} (i : Fin d) (f : ℝ →ᵇ ℝ) :
    ‖coordinatePullback i f‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_compContinuous_le ..

/-- The exact supremum-norm bound for the actual separated-coordinate sum. -/
theorem norm_separatedCoordinateSum_le {d : ℕ} (f : Fin d → ℝ →ᵇ ℝ) :
    ‖separatedCoordinateSum f‖ ≤ ∑ i, ‖f i‖ := by
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i _ => norm_coordinatePullback_le i (f i)

/-- The Euclidean norm is bounded by the sum of coordinate absolute values.
This supplies one uniform radius for the Cartesian product of almost periods. -/
theorem euclidean_norm_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i, |x i| := by
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i => PiLp.single 2 i (x i)
  have hx : (∑ i, v i) = x := by
    ext j
    simp [v]
  calc
    ‖x‖ = ‖∑ i, v i‖ := congrArg norm hx.symm
    _ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    _ = _ := by simp only [v,PiLp.norm_single,Real.norm_eq_abs]

theorem separatedCoordinateSum_translate_sub {d : ℕ} (f : Fin d → ℝ →ᵇ ℝ)
    (tau : EuclideanSpace ℝ (Fin d)) :
    bcfTranslate tau (separatedCoordinateSum f)-separatedCoordinateSum f =
      ∑ i, coordinatePullback i (bcfTranslate (tau i) (f i)-f i) := by
  ext x
  simp [separatedCoordinateSum, Finset.sum_sub_distrib, bcfTranslate, coordinatePullback]

/-- Finite separated-coordinate sums of genuine Bohr almost-periodic functions
are Bohr almost periodic on actual Euclidean space. -/
theorem bohrAlmostPeriodic_separatedCoordinateSum {d : ℕ} (hd : 0 < d)
    (f : Fin d → ℝ →ᵇ ℝ) (hf : ∀ i, BohrAlmostPeriodic (f i)) :
    BohrAlmostPeriodic (separatedCoordinateSum f) := by
  classical
  intro delta hdelta
  have hdreal : (0:ℝ) < d := by exact_mod_cast hd
  have heps : 0 < delta/(d:ℝ) := div_pos hdelta hdreal
  choose R hR hperiods using fun i => hf i (delta/(d:ℝ)) heps
  let i₀ : Fin d := ⟨0,hd⟩
  have hRpos : 0 < ∑ i, R i :=
    (hR i₀).trans_le (Finset.single_le_sum (fun i _ => (hR i).le) (Finset.mem_univ i₀))
  refine ⟨∑ i, R i,hRpos,?_⟩
  intro x
  choose tau htau hsmall using fun i => hperiods i (x i)
  let tauVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 tau
  have hdist : dist tauVec x ≤ ∑ i, R i := by
    rw [dist_eq_norm]
    apply (euclidean_norm_le_sum_abs (tauVec-x)).trans
    apply Finset.sum_le_sum
    intro i _
    change |tau i-x i| ≤ R i
    simpa only [Real.dist_eq] using htau i
  have hnorm : ‖bcfTranslate tauVec (separatedCoordinateSum f)-separatedCoordinateSum f‖ < delta := by
    rw [separatedCoordinateSum_translate_sub]
    calc
      ‖∑ i, coordinatePullback i (bcfTranslate (tauVec i) (f i)-f i)‖ ≤
          ∑ i, ‖coordinatePullback i (bcfTranslate (tauVec i) (f i)-f i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖bcfTranslate (tau i) (f i)-f i‖ := Finset.sum_le_sum fun i _ =>
        norm_coordinatePullback_le i (bcfTranslate (tau i) (f i)-f i)
      _ < ∑ _i : Fin d, delta/(d:ℝ) := by
        apply Finset.sum_lt_sum
        · intro i _
          exact (hsmall i).le
        · exact ⟨i₀, Finset.mem_univ i₀, hsmall i₀⟩
      _ = delta := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hdreal.ne']
  exact ⟨tauVec,hdist,hnorm⟩

/-- The paper's actual potential, with the same u in the first k coordinates
and w in the final coordinate. -/
noncomputable def repeatedSeparatedPotential (u w : ℝ →ᵇ ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin (k+1)) →ᵇ ℝ :=
  separatedCoordinateSum (Fin.lastCases w (fun _ : Fin k => u))

theorem repeatedSeparatedPotential_apply (u w : ℝ →ᵇ ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (k+1))) :
    repeatedSeparatedPotential u w k x =
      (∑ i : Fin k, u (x i.castSucc))+w (x (Fin.last k)) := by
  simp [repeatedSeparatedPotential,Fin.sum_univ_castSucc]

theorem norm_repeatedSeparatedPotential_le (u w : ℝ →ᵇ ℝ) (k : ℕ) :
    ‖repeatedSeparatedPotential u w k‖ ≤ (k:ℝ)*‖u‖+‖w‖ := by
  simpa [repeatedSeparatedPotential,Fin.sum_univ_castSucc,nsmul_eq_mul] using
    norm_separatedCoordinateSum_le (Fin.lastCases w (fun _ : Fin k => u))

theorem bohrAlmostPeriodic_repeatedSeparatedPotential {u w : ℝ →ᵇ ℝ}
    (hu : LimitPeriodic u) (hw : BohrAlmostPeriodic w) (k : ℕ) :
    BohrAlmostPeriodic (repeatedSeparatedPotential u w k) := by
  apply bohrAlmostPeriodic_separatedCoordinateSum (Nat.zero_lt_succ k)
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hw
  · simpa using hu.bohrAlmostPeriodic

theorem norm_repeatedSeparatedPotential_lt {u w : ℝ →ᵇ ℝ} {k : ℕ} (hk : 0 < k)
    {eta : ℝ} (hu : ‖u‖ < eta/(2*(k:ℝ))) (hw : ‖w‖ < eta/2) :
    ‖repeatedSeparatedPotential u w k‖ < eta :=
  (norm_repeatedSeparatedPotential_le u w k).trans_lt
    (potential_norm_budget (by exact_mod_cast hk) hu hw)

#print axioms coordinatePullback_apply
#print axioms separatedCoordinateSum_apply
#print axioms norm_coordinatePullback_le
#print axioms norm_separatedCoordinateSum_le
#print axioms euclidean_norm_le_sum_abs
#print axioms separatedCoordinateSum_translate_sub
#print axioms bohrAlmostPeriodic_separatedCoordinateSum
#print axioms repeatedSeparatedPotential_apply
#print axioms norm_repeatedSeparatedPotential_le
#print axioms bohrAlmostPeriodic_repeatedSeparatedPotential
#print axioms norm_repeatedSeparatedPotential_lt

end Cantor
