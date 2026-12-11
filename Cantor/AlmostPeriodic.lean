module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Bohr almost periodicity and limit periodicity

The almost-period condition uses the actual supremum norm of bounded continuous
functions. Relative density means one positive finite radius meeting the set
of strict delta-almost periods around every center. This is the usual Bohr
definition; no pointwise-only substitute or uniform-continuity hypothesis is
introduced. Limit periodicity is a norm limit of continuous periodic functions
with positive periods; continuous periodic functions on ℝ are automatically
bounded, as proved by the reused Mathlib theorem below.
-/

@[expose] public section

namespace Cantor

open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction

section Translation

variable {E : Type*} [NormedAddCommGroup E]

/-- Actual translation of a bounded continuous real function. -/
noncomputable def bcfTranslate (tau : E) (f : E →ᵇ ℝ) : E →ᵇ ℝ :=
  f.compContinuous ⟨fun x => x+tau, continuous_id.add continuous_const⟩

@[simp] theorem bcfTranslate_apply (tau x : E) (f : E →ᵇ ℝ) :
    bcfTranslate tau f x = f (x+tau) := rfl

theorem bcfTranslate_sub (tau : E) (f g : E →ᵇ ℝ) :
    bcfTranslate tau (f-g) = bcfTranslate tau f-bcfTranslate tau g := by
  ext x
  rfl

theorem norm_bcfTranslate_le (tau : E) (f : E →ᵇ ℝ) :
    ‖bcfTranslate tau f‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_compContinuous_le ..

theorem norm_bcfTranslate_sub_le (tau : E) (f g : E →ᵇ ℝ) :
    ‖bcfTranslate tau f-bcfTranslate tau g‖ ≤ ‖f-g‖ := by
  rw [← bcfTranslate_sub]
  exact norm_bcfTranslate_le tau (f-g)

/-- Bohr almost periodicity: the strict uniform almost-period set is relatively
dense, using a positive radius uniformly for every translation center. -/
def BohrAlmostPeriodic (f : E →ᵇ ℝ) : Prop :=
  ∀ delta : ℝ, 0 < delta → ∃ R : ℝ, 0 < R ∧
    ∀ x : E, ∃ tau : E, dist tau x ≤ R ∧ ‖bcfTranslate tau f-f‖ < delta

/-- Uniform perturbations change the almost-period norm by at most twice the
actual supremum-norm distance. -/
theorem almost_period_perturbation (tau : E) (f g : E →ᵇ ℝ) :
    ‖bcfTranslate tau f-f‖ ≤ 2*‖f-g‖+‖bcfTranslate tau g-g‖ := by
  calc
    ‖bcfTranslate tau f-f‖ ≤ ‖bcfTranslate tau f-bcfTranslate tau g‖+
        ‖bcfTranslate tau g-f‖ := by
      simpa only [dist_eq_norm] using dist_triangle (bcfTranslate tau f) (bcfTranslate tau g) f
    _ ≤ ‖f-g‖+(‖bcfTranslate tau g-g‖+‖g-f‖) :=
      add_le_add (norm_bcfTranslate_sub_le tau f g) (by
        simpa only [dist_eq_norm] using dist_triangle (bcfTranslate tau g) g f)
    _ = _ := by rw [norm_sub_rev g f]; ring

/-- Bohr almost periodicity is preserved by actual uniform limits. -/
theorem bohrAlmostPeriodic_of_tendsto {F : ℕ → E →ᵇ ℝ} {f : E →ᵇ ℝ}
    (hF : ∀ n, BohrAlmostPeriodic (F n)) (hlim : Tendsto F atTop (𝓝 f)) :
    BohrAlmostPeriodic f := by
  intro delta hdelta
  have hnear : ∀ᶠ n in atTop, ‖f-F n‖ < delta/4 := by
    have h := hlim.eventually (Metric.ball_mem_nhds f (by linarith : 0 < delta/4))
    filter_upwards [h] with n hn
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hn
  obtain ⟨n, hn⟩ := hnear.exists
  obtain ⟨R,hR,hperiods⟩ := hF n (delta/2) (by linarith)
  refine ⟨R,hR,?_⟩
  intro x
  obtain ⟨tau,htau,hsmall⟩ := hperiods x
  exact ⟨tau,htau,(almost_period_perturbation tau f (F n)).trans_lt (by linarith)⟩

end Translation

/-- A continuous real periodic function with a nonzero period has a genuine
bounded-continuous representative, with exactly the same point values. -/
noncomputable def boundedOfContinuousPeriodic (f : ℝ → ℝ) (hf : Continuous f)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic f T) : ℝ →ᵇ ℝ where
  toFun := f
  continuous_toFun := hf
  map_bounded' := Metric.isBounded_range_iff.mp (hp.isBounded_of_continuous hT.ne' hf)

@[simp] theorem boundedOfContinuousPeriodic_apply (f : ℝ → ℝ) (hf : Continuous f)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic f T) (x : ℝ) :
    boundedOfContinuousPeriodic f hf hT hp x = f x := rfl

/-- Every positive-period continuous real function is Bohr almost periodic.
Integer period multiples, including negative ones, supply relative density. -/
theorem bohrAlmostPeriodic_of_periodic {f : ℝ →ᵇ ℝ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic f T) : BohrAlmostPeriodic f := by
  intro delta hdelta
  refine ⟨T,hT,?_⟩
  intro x
  let z : ℤ := ⌊x/T⌋
  let tau : ℝ := (z:ℝ)*T
  have hlo : tau ≤ x := by
    have h := (le_div_iff₀ hT).mp (Int.floor_le (x/T))
    exact h
  have hhi : x < tau+T := by
    have h := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x/T))
    dsimp [tau,z]
    nlinarith
  have hdist : dist tau x ≤ T := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  have htranslate : bcfTranslate tau f = f := by
    ext y
    exact hp.int_mul z y
  refine ⟨tau,hdist,?_⟩
  rw [htranslate, sub_self, norm_zero]
  exact hdelta

/-- Limit-periodic real functions are uniform limits of continuous periodic
functions with positive periods. The actual BCF norm metrizes this convergence. -/
def LimitPeriodic (f : ℝ →ᵇ ℝ) : Prop :=
  ∃ F : ℕ → ℝ →ᵇ ℝ, Tendsto F atTop (𝓝 f) ∧
    ∀ n, ∃ T : ℝ, 0 < T ∧ Function.Periodic (F n) T

theorem limitPeriodic_iff_uniform_limit (f : ℝ →ᵇ ℝ) :
    LimitPeriodic f ↔ ∃ F : ℕ → ℝ →ᵇ ℝ,
      TendstoUniformly (fun n => F n) f atTop ∧
      ∀ n, ∃ T : ℝ, 0 < T ∧ Function.Periodic (F n) T := by
  simp only [LimitPeriodic, BoundedContinuousFunction.tendsto_iff_tendstoUniformly]

/-- Equivalence with the literal plain-function formulation: uniform limits
of continuous periodic functions on ℝ with positive periods. Boundedness of
the approximants is proved rather than added as a hypothesis. -/
theorem limitPeriodic_iff_plain_uniform_limit (f : ℝ →ᵇ ℝ) :
    LimitPeriodic f ↔ ∃ F : ℕ → ℝ → ℝ,
      (∀ n, Continuous (F n)) ∧
      (∀ n, ∃ T : ℝ, 0 < T ∧ Function.Periodic (F n) T) ∧
      TendstoUniformly F f atTop := by
  classical
  constructor
  · rintro ⟨F,hlim,hperiods⟩
    exact ⟨fun n => F n, fun n => (F n).continuous,hperiods,
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩
  · rintro ⟨F,hcontinuous,hperiods,hlim⟩
    choose T hT hp using hperiods
    let G : ℕ → ℝ →ᵇ ℝ := fun n => boundedOfContinuousPeriodic (F n) (hcontinuous n) (hT n) (hp n)
    refine ⟨G,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr hlim,?_⟩
    intro n
    exact ⟨T n,hT n,hp n⟩

theorem LimitPeriodic.bohrAlmostPeriodic {f : ℝ →ᵇ ℝ} (hf : LimitPeriodic f) :
    BohrAlmostPeriodic f := by
  obtain ⟨F,hlim,hperiods⟩ := hf
  apply bohrAlmostPeriodic_of_tendsto _ hlim
  intro n
  obtain ⟨T,hT,hp⟩ := hperiods n
  exact bohrAlmostPeriodic_of_periodic hT hp

#print axioms bcfTranslate_apply
#print axioms bcfTranslate_sub
#print axioms norm_bcfTranslate_le
#print axioms norm_bcfTranslate_sub_le
#print axioms almost_period_perturbation
#print axioms bohrAlmostPeriodic_of_tendsto
#print axioms boundedOfContinuousPeriodic_apply
#print axioms bohrAlmostPeriodic_of_periodic
#print axioms limitPeriodic_iff_uniform_limit
#print axioms limitPeriodic_iff_plain_uniform_limit
#print axioms LimitPeriodic.bohrAlmostPeriodic

end Cantor
