module

public import TauCeti.Analysis.ODE.Hill.Floquet
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.InnerProductSpace.PiL2

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Perfect
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Distribution.Sobolev

/-!
# Full geometric, thin-spectrum and finite-tensor statements

The first two declarations state the complete geometric construction (Theorem
3.1) and interval-merging lemma (Lemma 3.2). The cover hypothesis allows arbitrary
bounded sets of the stated diameter, so in particular every interval convention
in the manuscript is included. Supporting declarations retain their stated scope.
The full finite tensor theorem (Lemma 4.2) is stated below, with the ordinary
closed algebraic tensor graph explicitly specified. Full Proposition 2.1 uses
the actual continuum operator, specified by its exact H² domain and entire
ordinary weak differential graph. Full inverse Proposition 4.1, Theorem 1.1
and the independent null-set construction are also stated below. Statement
elaboration and Solution proof checking are recorded separately.

The deliberate statement holes below belong only to the audited Challenge.
-/

public section

namespace CantorPaper

open Set MeasureTheory
open scoped Pointwise Topology BigOperators BoundedContinuousFunction

theorem homogeneous_cantor_nowhere_dense_sum {D : Set ℝ} {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hDcompact : IsCompact D) (hDnonempty : D.Nonempty)
    (hcovers : ∀ j, ∃ S : Finset (Set ℝ), S.card ≤ M j ∧
      (∀ A ∈ S, Bornology.IsBounded A ∧ Metric.diam A ≤ rho j) ∧ D ⊆ ⋃ A ∈ S, A)
    (hM : ∀ j, 1 ≤ M j) (hrho : ∀ j, rho j ∈ Ioo (0:ℝ) 1)
    (hratio : Filter.Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j:ℝ)+1))^2) Filter.atTop Filter.atTop)
    {gamma : ℝ} (hgamma : 0<gamma) (hgamma1 : gamma<1) :
    ∃ B : Set ℝ, IsCompact B ∧ B ⊆ Icc 0 1 ∧ 0 ∈ B ∧ 1 ∈ B ∧
      ENNReal.ofReal (1-gamma) < volume B ∧ IsNowhereDense (D+B) ∧
      (∀ x ∈ B, ∀ r : ℝ, 0<r → r≤1 →
        ENNReal.ofReal ((7/16:ℝ)*r) ≤ volume (B ∩ Ioo (x-r) (x+r))) ∧
      B.Nonempty ∧ Perfect B ∧ IsNowhereDense B := by
  sorry

theorem interval_merging (S : Finset (ℝ×ℝ)) {M : ℕ} {delta tau : ℝ}
    (hM : 1≤M) (hcard : S.card≤M) (hdelta : 0<delta) (htau : 1≤tau)
    (hproper : ∀ p∈S, p.1<p.2) (hlen : ∀ p∈S, p.2-p.1≤delta) :
    ∃ G : Finset (ℝ×ℝ), G.card≤M ∧ (∀ p∈G, p.1<p.2) ∧
      (∀ p∈S, ∃ q∈G, Ioo p.1 p.2 ⊆ Ioo q.1 q.2) ∧
      (∀ q∈G, ∃ p∈S, Ioo p.1 p.2 ⊆ Ioo q.1 q.2) ∧
      (∀ p∈G, ∀ q∈G, p≠q →
        tau*min (p.2-p.1) (q.2-q.1) ≤ max 0 (max (q.1-p.2) (p.1-q.2))) ∧
      (∀ p∈G, ∀ q∈G, p≠q → Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) ∧
      G.sum (fun p : ℝ×ℝ => p.2-p.1) ≤ delta*(M:ℝ)^(Real.log (tau+2)/Real.log 2) := by
  sorry

theorem halfLine_sum_identity {A B : Set ℝ}
    (hA : A ⊆ Ici 0) (hA0 : 0 ∈ A) (hB : B ⊆ Icc 0 1) :
    A + (B ∪ Ici 1) = (((A ∩ Icc 0 1) + B) ∩ Icc 0 1) ∪ Ici 1 := by
  sorry

theorem clipped_sum_density {D B : Set ℝ} {κ : ℝ}
    (hD : D ⊆ Ici 0) (hD0 : 0 ∈ D) (hB : B ⊆ Icc 0 1) (hB1 : 1 ∈ B)
    (hden : ∀ b ∈ B, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ * r) ≤ volume (B ∩ Ioo (b-r) (b+r))) :
    ∀ c ∈ (D + B) ∩ Icc 0 1, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((κ / 2) * r) ≤
        volume (((D + B) ∩ Icc 0 1) ∩ Ioo (c-r) (c+r)) := by
  sorry

theorem perfect_of_local_density {C : Set ℝ} {κ : ℝ} (hC : IsClosed C)
    (hκ : 0 < κ)
    (hden : ∀ x ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ*r) ≤ volume (C ∩ Ioo (x-r) (x+r))) : Perfect C := by
  sorry

theorem geometric_assembly {D B : Set ℝ} {γ : ℝ}
    (hDcompact : IsCompact D) (hDnonneg : D ⊆ Ici 0) (hD0 : 0 ∈ D)
    (hBcompact : IsCompact B) (hBsub : B ⊆ Icc 0 1)
    (hB0 : 0 ∈ B) (hB1 : 1 ∈ B)
    (hND : IsNowhereDense (D+B))
    (hmeasure : ENNReal.ofReal (1-γ) < volume B)
    (hden : ∀ b ∈ B, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((7/16 : ℝ)*r) ≤ volume (B ∩ Ioo (b-r) (b+r))) :
    ∃ C : Set ℝ, C = (D+B) ∩ Icc 0 1 ∧
      C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsNowhereDense C ∧
      C ⊆ Icc 0 1 ∧ 0 ∈ C ∧ 1 ∈ C ∧
      ENNReal.ofReal (1-γ) < volume C ∧
      (∀ c ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal ((7/32 : ℝ)*r) ≤ volume (C ∩ Ioo (c-r) (c+r))) := by
  sorry

theorem halfLine_extension_density {B : Set ℝ} {κ : ℝ}
    (hB : B ⊆ Icc 0 1) (hB0 : 0 ∈ B) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hden : ∀ b ∈ B, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ*r) ≤ volume (B ∩ Ioo (b-r) (b+r))) :
    ∀ x ∈ B ∪ Ici 1, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ*r) ≤ volume ((B ∪ Ici 1) ∩ Ioo (x-r) (x+r)) := by
  sorry

theorem trace_term_bound {a b mu : ℝ} (ha : a ≤ mu) (hb : mu ≤ b) :
    |a + b - 2 * mu| ≤ b - a := by
  sorry

theorem trace_tsum_bound {ι : Type*} (a b mu : ι → ℝ)
    (hg : Summable fun i => b i - a i)
    (ha : ∀ i, a i ≤ mu i) (hb : ∀ i, mu i ≤ b i) :
    |∑' i, (a i + b i - 2 * mu i)| ≤ ∑' i, (b i - a i) := by
  sorry

theorem trace_uniform_norm_bound {ι : Type*} (a b : ι → ℝ) (mu : ι → ℝ → ℝ)
    (w : ℝ →ᵇ ℝ) (hg : Summable fun i => b i - a i)
    (ha : ∀ i x, a i ≤ mu i x) (hb : ∀ i x, mu i x ≤ b i)
    (htrace : ∀ᵐ x ∂volume, w x = ∑' i, (a i + b i - 2 * mu i x)) :
    ‖w‖ ≤ ∑' i, (b i - a i) := by
  sorry

theorem stage_ratio_hasSum :
    HasSum (fun n : ℕ => 1 / (2 : ℝ) ^ (n + 5)) (1 / 16 : ℝ) := by
  sorry

theorem stage_ratio_tsum :
    (∑' n : ℕ, 1 / (2 : ℝ) ^ (n + 5)) = (1 / 16 : ℝ) := by
  sorry

theorem small_radius_density_arithmetic (r : ℝ) :
    2 * r - r - 2 * r * (1 / 16) = (7 / 8 : ℝ) * r := by
  sorry

theorem half_radius_density_arithmetic :
    (7 / 8 : ℝ) * (1 / 2) = (7 / 16 : ℝ) := by
  sorry

theorem clipped_density_arithmetic (r : ℝ) :
    (7 / 16 : ℝ) * (r / 2) = (7 / 32 : ℝ) * r := by
  sorry

theorem potential_norm_budget {k u w eta : ℝ} (hk : 0 < k)
    (hu : u < eta / (2 * k)) (hw : w < eta / 2) :
    k * u + w < eta := by
  sorry

end CantorPaper

/-! The operator specification and full Proposition 2.1 were independently
prepared from the paper by the separate operator_foundations AI agent.
The operator value hole is constrained by its exact H² domain and complete
ordinary weak differential graph. Its self-adjointness is a conclusion. -/

@[expose] public noncomputable section

namespace CantorPaper

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped BoundedContinuousFunction SchwartzMap Laplacian Topology

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual continuum differential operator on genuine complex L²(E). -/
def schrodinger (V : E →ᵇ ℝ) :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) := by sorry

theorem schrodinger_domain (V : E →ᵇ ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    f ∈ (schrodinger E V).domain ↔
      TemperedDistribution.MemSobolev 2 2 (Lp.toTemperedDistribution f) := by sorry

/-- The complete ordinary weak graph of −Δ+V, against every Schwartz test. -/
theorem schrodinger_weak_graph (V : E →ᵇ ℝ) (f g : Lp ℂ 2 (volume : Measure E)) :
    (f,g) ∈ (schrodinger E V).graph ↔
      ∀ phi : 𝓢(E,ℂ),
        (∫ x, phi x * g x) = -(∫ x, (Δ phi) x * f x) +
          ∫ x, ((V x : ℂ) * phi x) * f x := by sorry

theorem schrodinger_isSelfAdjoint (V : E →ᵇ ℝ) :
    IsSelfAdjoint (schrodinger E V) := by sorry

/-- Actual uniform limits of bounded continuous periodic potentials. -/
abbrev LimitPeriodic (u : ℝ →ᵇ ℝ) : Prop :=
  ∃ q : ℕ → ℝ →ᵇ ℝ, Tendsto q atTop (𝓝 u) ∧
    ∀ n, ∃ T : ℝ, 0 < T ∧ Function.Periodic (q n : ℝ → ℝ) T

/-- Full Proposition 2.1 with the exact minimum and covering scale. -/
theorem thin_limit_periodic_spectrum (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ u : ℝ →ᵇ ℝ, LimitPeriodic u ∧ ‖u‖ < alpha ∧
      IsLeast (schrodinger ℝ u).realSpectrum 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ → ℝ,
        (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
        ∀ n, ∃ S : Finset ℝ, (S.card : ℝ) ≤ c*T n ∧
          ∀ energy ∈ (schrodinger ℝ u).realSpectrum ∩ Icc 0 1,
            ∃ a ∈ S, energy ∈ Icc a (a + 2*Real.exp (-Real.sqrt (T n))) := by sorry

end CantorPaper



/-! The closed tensor sum and the full finite-family tensor theorem.
The compared definition is constrained by its complete algebraic graph,
self-adjointness and lower-bound statements below. Pure AC uses the actual
canonical PVM. No spectral identity is a field of the operator bundle. -/

@[expose] public noncomputable section

namespace CantorPaper

open MeasureTheory UniformSpace TensorProduct
open scoped TensorProduct Pointwise InnerProductSpace

universe u

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The ordinary closed algebraic tensor sum; its full graph is specified
by `closedTensorSum_graph`, rather than by a supplied spectral property. -/
def closedTensorSum (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    Completion (E ⊗[ℂ] F) →ₗ.[ℂ] Completion (E ⊗[ℂ] F) := by sorry

theorem closedTensorSum_isSelfAdjoint (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) : IsSelfAdjoint (closedTensorSum A B hA hB) := by sorry

theorem closedTensorSum_graph (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (closedTensorSum A B hA hB).graph =
      (Submodule.span ℂ (Set.range fun p : A.domain × B.domain =>
        (((((p.1:E) ⊗ₜ[ℂ] (p.2:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))),
          (((A p.1 ⊗ₜ[ℂ] (p.2:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) +
            ((((p.1:E) ⊗ₜ[ℂ] B p.2 : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))))))).topologicalClosure := by sorry

theorem closedTensorSum_lowerBound (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {alpha beta : ℝ}
    (hAlow : ∀ x : A.domain, alpha*‖(x:E)‖^2 ≤ Complex.re ⟪A x,(x:E)⟫_ℂ)
    (hBlow : ∀ y : B.domain, beta*‖(y:F)‖^2 ≤ Complex.re ⟪B y,(y:F)⟫_ℂ) :
    ∀ z : (closedTensorSum A B hA hB).domain,
      (alpha+beta)*‖(z:Completion (E ⊗[ℂ] F))‖^2 ≤
        Complex.re ⟪closedTensorSum A B hA hB z,(z:Completion (E ⊗[ℂ] F))⟫_ℂ := by sorry

/-- Only the ordinary input data of Lemma 4.2: a complex Hilbert space,
an actual self-adjoint operator, and its lower quadratic-form bound. -/
structure SemiboundedOperator where
  carrier : Type u
  [normedGroup : NormedAddCommGroup carrier]
  [innerSpace : InnerProductSpace ℂ carrier]
  [complete : CompleteSpace carrier]
  operator : carrier →ₗ.[ℂ] carrier
  selfAdjoint : IsSelfAdjoint operator
  lowerBound : ℝ
  lower_bound : ∀ x : operator.domain,
    lowerBound*‖(x:carrier)‖^2 ≤ Complex.re ⟪operator x,(x:carrier)⟫_ℂ

attribute [instance] SemiboundedOperator.normedGroup SemiboundedOperator.innerSpace
  SemiboundedOperator.complete
instance : CoeSort SemiboundedOperator (Type u) := ⟨SemiboundedOperator.carrier⟩

namespace SemiboundedOperator

/-- Binary closed tensor sum, with the proved ordinary lower bound. -/
abbrev tensor (A B : SemiboundedOperator.{u}) : SemiboundedOperator.{u} where
  carrier := Completion (A ⊗[ℂ] B)
  normedGroup := inferInstance
  innerSpace := inferInstance
  complete := inferInstance
  operator := closedTensorSum A.operator B.operator A.selfAdjoint B.selfAdjoint
  selfAdjoint := closedTensorSum_isSelfAdjoint A.operator B.operator A.selfAdjoint B.selfAdjoint
  lowerBound := A.lowerBound+B.lowerBound
  lower_bound := closedTensorSum_lowerBound A.operator B.operator A.selfAdjoint B.selfAdjoint
    A.lower_bound B.lower_bound

/-- Absolute continuity of every genuine diagonal canonical spectral measure. -/
abbrev PureAC (A : SemiboundedOperator.{u}) : Prop :=
  ∀ x : A, (A.operator.spectralPVM A.selfAdjoint).diag x ≪ volume

/-- The iterated ordinary closed tensor sum of a nonempty finite family.
The family has 1+L.length factors on arbitrary, possibly different spaces. -/
abbrev tensorFold (A : SemiboundedOperator.{u}) (L : List SemiboundedOperator.{u}) : SemiboundedOperator.{u} :=
  L.foldl tensor A

end SemiboundedOperator

/-- Lemma 4.2: the exact finite Minkowski spectral sum, with no closure. -/
theorem finite_tensor_spectrum (A : SemiboundedOperator.{u}) (L : List SemiboundedOperator.{u}) :
    (SemiboundedOperator.tensorFold A L).operator.realSpectrum =
      A.operator.realSpectrum + (L.map (fun B => B.operator.realSpectrum)).sum := by sorry

/-- Lemma 4.2: any one purely absolutely continuous factor suffices. -/
theorem finite_tensor_pureAC (A : SemiboundedOperator.{u}) (L : List SemiboundedOperator.{u})
    (hAC : A.PureAC ∨ ∃ B ∈ L, B.PureAC) : (SemiboundedOperator.tensorFold A L).PureAC := by sorry

end CantorPaper

@[expose] public noncomputable section

namespace CantorPaper

open Set
open scoped BoundedContinuousFunction

/-- Trace of the actual Cauchy-data monodromy for −u''+Vu=energy*u.
Tau Ceti's Hill convention is u''+(lambda+Q)u=0, hence Q=−V. -/
abbrev periodicDiscriminant (V : ℝ→ᵇℝ) (T energy : ℝ) : ℝ :=
  (TauCeti.hillWI (-(V:ℝ→ℝ)) (energy:ℂ) T).re+
    (deriv (TauCeti.hillWII (-(V:ℝ→ℝ)) (energy:ℂ)) T).re

/-- Nondegenerate Floquet bands meeting the closed window, represented by
their two endpoints; a window-endpoint intersection is included. -/
abbrev periodicBandsMeeting (V : ℝ→ᵇℝ) (T R : ℝ) : Set (ℝ×ℝ) :=
  {p | p.1<p.2 ∧ |periodicDiscriminant V T p.1|=((2:ℕ):ℝ) ∧
    |periodicDiscriminant V T p.2|=((2:ℕ):ℝ) ∧
    (∀ x∈Ioo p.1 p.2, |periodicDiscriminant V T x|<((2:ℕ):ℝ)) ∧
    ∃ x∈Icc p.1 p.2, x∈Icc (-R) R}

theorem sharp_periodic_band_count (V : ℝ→ᵇℝ) {T R : ℝ} (hT : 0<T)
    (hper : Function.Periodic (V:ℝ→ℝ) T) (hR : 0≤R) :
    (periodicBandsMeeting V T R).Finite ∧
      ((periodicBandsMeeting V T R).ncard:ℝ)≤1+(T/Real.pi)*Real.sqrt (R+‖V‖) := by
  sorry

end CantorPaper

@[expose] public noncomputable section

namespace CantorPaper

open Set MeasureTheory
open scoped BoundedContinuousFunction

/-- Full quoted approximation: every sufficiently large integer N, actual
period N*T, strict supremum-norm perturbation and total spectral measure. -/
theorem exponentially_thin_periodic_approximation (V : ℝ→ᵇℝ)
    {T epsilon R : ℝ} (hT : 0<T) (hper : Function.Periodic (V:ℝ→ℝ) T)
    (hepsilon : 0<epsilon) (hR : 1<R) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → 0<N ∧ ∃ U : ℝ→ᵇℝ,
      Function.Periodic (U:ℝ→ℝ) ((N:ℝ)*T) ∧ ‖U-V‖<epsilon ∧
      volume ((schrodinger ℝ U).realSpectrum∩Icc (-R) R)≤
        ENNReal.ofReal (Real.exp (-Real.sqrt ((N:ℝ)*T))) := by
  sorry

end CantorPaper

@[expose] public noncomputable section

namespace CantorPaper

open Set MeasureTheory Filter
open scoped BoundedContinuousFunction Topology BigOperators

/-- Actual supremum-norm Bohr almost periods, relatively dense in Euclidean
space. No pointwise substitute or uniform-continuity premise is used. -/
abbrev BohrAlmostPeriodic {E : Type*} [NormedAddCommGroup E] (f : E→ᵇℝ) : Prop :=
  ∀ delta : ℝ, 0<delta → ∃ R : ℝ, 0<R ∧ ∀ x : E, ∃ tau : E,
    dist tau x≤R ∧
      ‖f.compContinuous ⟨fun y => y+tau,continuous_id.add continuous_const⟩-f‖<delta

/-- Actual complementary-gap endpoints. Under the inverse theorem's minimum
and density hypotheses these are exactly the components of (0,∞)\E. -/
abbrev ComplementaryGap (E : Set ℝ) : Type :=
  {p : ℝ×ℝ // p.1∈E ∧ p.2∈E ∧ p.1<p.2 ∧ ∀ x∈Ioo p.1 p.2, x∉E}



/-- Full Proposition 4.1 on every original homogeneous unbounded half-line
set, including empty, finite or infinite gap families. -/
theorem inverse_spectral_realization (E : Set ℝ) (hclosed : IsClosed E)
    (hmin : IsLeast E 0) (hunbounded : ¬BddAbove E)
    (hhomogeneous : ∃ kappa : ℝ, 0<kappa ∧ ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgaps : Summable (fun g : ComplementaryGap E => g.val.2-g.val.1)) :
    ∃ w : ℝ→ᵇℝ, BohrAlmostPeriodic w ∧ (∀ f : Lp ℂ 2 (volume:Measure ℝ), ((schrodinger ℝ w).spectralPVM (schrodinger_isSelfAdjoint ℝ w)).diag f ≪ volume) ∧
      (schrodinger ℝ w).realSpectrum=E ∧
      ‖w‖≤∑' g : ComplementaryGap E, (g.val.2-g.val.1) := by
  sorry

/-- Full Theorem 1.1. Dimension is k+1, k≥1, which ranges over exactly every
integer d≥2. The potential is explicitly required to have the paper's
separated form with the same u in all first k coordinates. -/
theorem cantor_spectrum_and_half_line {k : ℕ} (hk : 1≤k)
    {eta epsilon : ℝ} (heta : 0<eta) (hepsilon : 0<epsilon) (hepsilon1 : epsilon<1) :
    ∃ (u w : ℝ→ᵇℝ) (V : EuclideanSpace ℝ (Fin (k+1))→ᵇℝ) (C : Set ℝ),
      LimitPeriodic u ∧ BohrAlmostPeriodic w ∧ BohrAlmostPeriodic V ∧ ‖V‖<eta ∧
      (∀ x, V x=(∑ i : Fin k, u (x i.castSucc))+w (x (Fin.last k))) ∧
      (schrodinger (EuclideanSpace ℝ (Fin (k+1))) V).realSpectrum=C∪Ici 1 ∧
      (∀ f : Lp ℂ 2 (volume:Measure (EuclideanSpace ℝ (Fin (k+1)))), ((schrodinger (EuclideanSpace ℝ (Fin (k+1))) V).spectralPVM (schrodinger_isSelfAdjoint (EuclideanSpace ℝ (Fin (k+1))) V)).diag f ≪ volume) ∧
      C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsNowhereDense C ∧
      C⊆Icc 0 1 ∧ 0∈C ∧ 1∈C ∧ ENNReal.ofReal (1-epsilon)<volume C ∧
      (∀ x∈C, ∀ r : ℝ, 0<r → r≤1 →
        ENNReal.ofReal ((7/32:ℝ)*r)≤volume (C∩Ioo (x-r) (x+r))) := by
  sorry

end CantorPaper

@[expose] public noncomputable section

namespace CantorPaper

open Set MeasureTheory
open scoped Pointwise

/-- The independent null-set construction preceding Theorem 3.1.
No logarithmic covering or homogeneity premise is imposed. -/
theorem large_compact_nowhereDense_sum_of_null {D : Set ℝ}
    (hD : IsCompact D) (hnull : volume D=0) {gamma : ℝ}
    (hgamma : 0<gamma) (hgamma1 : gamma<1) :
    ∃ B : Set ℝ,B.Nonempty ∧ IsCompact B ∧ B⊆Icc 0 1 ∧
      ENNReal.ofReal (1-gamma)<volume B ∧ IsNowhereDense (D+B) := by
  sorry

end CantorPaper
