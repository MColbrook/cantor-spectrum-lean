module

public import Cantor.ThinSpectrum.EveryLargePeriod
public import Cantor.ThinSpectrum.ManuscriptIteration.Proposition
public import Cantor.NullSumConstruction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Cantor.MainAssembly.OriginalInverse

public import Cantor.ThinSpectrum.SharpBandCount.PairCount

public import Cantor.Geometry
public import Cantor.TraceBounds
public import Cantor.Constants
public import Cantor.TensorSpectrum.TensorSum
public import Cantor.CantorConstruction
public import Cantor.CoversFromSets
public import Cantor.IntervalMergingStatement
public import Cantor.Operators.WeakGraph
public import Cantor.ThinSpectrum.ThinLimit

/-! Actual proofs of the full paper Challenge, including inverse realization
and the separated almost-periodic Schrödinger construction. -/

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
      B.Nonempty ∧ Perfect B ∧ IsNowhereDense B :=
  Cantor.homogeneous_cantor_nowhere_dense_sum hDcompact hDnonempty
    (Cantor.intervalCovers_of_bounded_set_covers hcovers) hM hrho hratio hgamma hgamma1

theorem interval_merging (S : Finset (ℝ×ℝ)) {M : ℕ} {delta tau : ℝ}
    (hM : 1≤M) (hcard : S.card≤M) (hdelta : 0<delta) (htau : 1≤tau)
    (hproper : ∀ p∈S, p.1<p.2) (hlen : ∀ p∈S, p.2-p.1≤delta) :
    ∃ G : Finset (ℝ×ℝ), G.card≤M ∧ (∀ p∈G, p.1<p.2) ∧
      (∀ p∈S, ∃ q∈G, Ioo p.1 p.2 ⊆ Ioo q.1 q.2) ∧
      (∀ q∈G, ∃ p∈S, Ioo p.1 p.2 ⊆ Ioo q.1 q.2) ∧
      (∀ p∈G, ∀ q∈G, p≠q →
        tau*min (p.2-p.1) (q.2-q.1) ≤ max 0 (max (q.1-p.2) (p.1-q.2))) ∧
      (∀ p∈G, ∀ q∈G, p≠q → Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) ∧
      G.sum (fun p : ℝ×ℝ => p.2-p.1) ≤ delta*(M:ℝ)^(Real.log (tau+2)/Real.log 2) :=
  Cantor.interval_merging_pairs S hM hcard hdelta htau hproper hlen

theorem halfLine_sum_identity {A B : Set ℝ}
    (hA : A ⊆ Ici 0) (hA0 : 0 ∈ A) (hB : B ⊆ Icc 0 1) :
    A + (B ∪ Ici 1) = (((A ∩ Icc 0 1) + B) ∩ Icc 0 1) ∪ Ici 1 :=
  Cantor.halfLine_sum_identity hA hA0 hB

theorem clipped_sum_density {D B : Set ℝ} {κ : ℝ}
    (hD : D ⊆ Ici 0) (hD0 : 0 ∈ D) (hB : B ⊆ Icc 0 1) (hB1 : 1 ∈ B)
    (hden : ∀ b ∈ B, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ * r) ≤ volume (B ∩ Ioo (b-r) (b+r))) :
    ∀ c ∈ (D + B) ∩ Icc 0 1, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((κ / 2) * r) ≤
        volume (((D + B) ∩ Icc 0 1) ∩ Ioo (c-r) (c+r)) :=
  Cantor.clipped_sum_density hD hD0 hB hB1 hden

theorem perfect_of_local_density {C : Set ℝ} {κ : ℝ} (hC : IsClosed C)
    (hκ : 0 < κ)
    (hden : ∀ x ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ*r) ≤ volume (C ∩ Ioo (x-r) (x+r))) : Perfect C :=
  Cantor.perfect_of_local_density hC hκ hden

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
        ENNReal.ofReal ((7/32 : ℝ)*r) ≤ volume (C ∩ Ioo (c-r) (c+r))) :=
  Cantor.geometric_assembly hDcompact hDnonneg hD0 hBcompact hBsub hB0 hB1 hND hmeasure hden

theorem halfLine_extension_density {B : Set ℝ} {κ : ℝ}
    (hB : B ⊆ Icc 0 1) (hB0 : 0 ∈ B) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hden : ∀ b ∈ B, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ*r) ≤ volume (B ∩ Ioo (b-r) (b+r))) :
    ∀ x ∈ B ∪ Ici 1, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ*r) ≤ volume ((B ∪ Ici 1) ∩ Ioo (x-r) (x+r)) :=
  Cantor.halfLine_extension_density hB hB0 hκ hκ1 hden

theorem trace_term_bound {a b mu : ℝ} (ha : a ≤ mu) (hb : mu ≤ b) :
    |a + b - 2 * mu| ≤ b - a :=
  Cantor.trace_term_bound ha hb

theorem trace_tsum_bound {ι : Type*} (a b mu : ι → ℝ)
    (hg : Summable fun i => b i - a i)
    (ha : ∀ i, a i ≤ mu i) (hb : ∀ i, mu i ≤ b i) :
    |∑' i, (a i + b i - 2 * mu i)| ≤ ∑' i, (b i - a i) :=
  Cantor.trace_tsum_bound a b mu hg ha hb

theorem trace_uniform_norm_bound {ι : Type*} (a b : ι → ℝ) (mu : ι → ℝ → ℝ)
    (w : ℝ →ᵇ ℝ) (hg : Summable fun i => b i - a i)
    (ha : ∀ i x, a i ≤ mu i x) (hb : ∀ i x, mu i x ≤ b i)
    (htrace : ∀ᵐ x ∂volume, w x = ∑' i, (a i + b i - 2 * mu i x)) :
    ‖w‖ ≤ ∑' i, (b i - a i) :=
  Cantor.trace_uniform_norm_bound a b mu w hg ha hb htrace

theorem stage_ratio_hasSum :
    HasSum (fun n : ℕ => 1 / (2 : ℝ) ^ (n + 5)) (1 / 16 : ℝ) :=
  Cantor.stage_ratio_hasSum

theorem stage_ratio_tsum :
    (∑' n : ℕ, 1 / (2 : ℝ) ^ (n + 5)) = (1 / 16 : ℝ) :=
  Cantor.stage_ratio_tsum

theorem small_radius_density_arithmetic (r : ℝ) :
    2 * r - r - 2 * r * (1 / 16) = (7 / 8 : ℝ) * r :=
  Cantor.small_radius_density_arithmetic r

theorem half_radius_density_arithmetic :
    (7 / 8 : ℝ) * (1 / 2) = (7 / 16 : ℝ) :=
  Cantor.half_radius_density_arithmetic

theorem clipped_density_arithmetic (r : ℝ) :
    (7 / 16 : ℝ) * (r / 2) = (7 / 32 : ℝ) * r :=
  Cantor.clipped_density_arithmetic r

theorem potential_norm_budget {k u w eta : ℝ} (hk : 0 < k)
    (hu : u < eta / (2 * k)) (hw : w < eta / 2) :
    k * u + w < eta :=
  Cantor.potential_norm_budget hk hu hw

end CantorPaper

#print axioms CantorPaper.homogeneous_cantor_nowhere_dense_sum
#print axioms CantorPaper.interval_merging
#print axioms CantorPaper.halfLine_sum_identity
#print axioms CantorPaper.clipped_sum_density
#print axioms CantorPaper.perfect_of_local_density
#print axioms CantorPaper.geometric_assembly
#print axioms CantorPaper.halfLine_extension_density
#print axioms CantorPaper.trace_term_bound
#print axioms CantorPaper.trace_tsum_bound
#print axioms CantorPaper.trace_uniform_norm_bound
#print axioms CantorPaper.stage_ratio_hasSum
#print axioms CantorPaper.stage_ratio_tsum
#print axioms CantorPaper.small_radius_density_arithmetic
#print axioms CantorPaper.half_radius_density_arithmetic
#print axioms CantorPaper.clipped_density_arithmetic
#print axioms CantorPaper.potential_norm_budget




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
    Completion (E ⊗[ℂ] F) →ₗ.[ℂ] Completion (E ⊗[ℂ] F) := Cantor.TensorSpectrum.tensorSum A B hA hB

theorem closedTensorSum_isSelfAdjoint (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) : IsSelfAdjoint (closedTensorSum A B hA hB) := Cantor.TensorSpectrum.tensorSum_isSelfAdjoint A B hA hB

theorem closedTensorSum_graph (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (closedTensorSum A B hA hB).graph =
      (Submodule.span ℂ (Set.range fun p : A.domain × B.domain =>
        (((((p.1:E) ⊗ₜ[ℂ] (p.2:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))),
          (((A p.1 ⊗ₜ[ℂ] (p.2:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) +
            ((((p.1:E) ⊗ₜ[ℂ] B p.2 : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))))))).topologicalClosure := Cantor.TensorSpectrum.tensorSum_graph A B hA hB

theorem closedTensorSum_lowerBound (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {alpha beta : ℝ}
    (hAlow : ∀ x : A.domain, alpha*‖(x:E)‖^2 ≤ Complex.re ⟪A x,(x:E)⟫_ℂ)
    (hBlow : ∀ y : B.domain, beta*‖(y:F)‖^2 ≤ Complex.re ⟪B y,(y:F)⟫_ℂ) :
    ∀ z : (closedTensorSum A B hA hB).domain,
      (alpha+beta)*‖(z:Completion (E ⊗[ℂ] F))‖^2 ≤
        Complex.re ⟪closedTensorSum A B hA hB z,(z:Completion (E ⊗[ℂ] F))⟫_ℂ := Cantor.TensorSpectrum.tensorSum_lowerBound A B hA hB hAlow hBlow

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
      A.operator.realSpectrum + (L.map (fun B => B.operator.realSpectrum)).sum := by
  induction L generalizing A with
  | nil => simp only [SemiboundedOperator.tensorFold,List.foldl_nil,List.map_nil,List.sum_nil,add_zero]; rfl
  | cons B L ih =>
    change (SemiboundedOperator.tensorFold (A.tensor B) L).operator.realSpectrum = _
    rw [ih]
    have hb : (A.tensor B).operator.realSpectrum = A.operator.realSpectrum+B.operator.realSpectrum :=
      Cantor.TensorSpectrum.tensorSum_realSpectrum A.operator B.operator A.selfAdjoint B.selfAdjoint
        A.lower_bound B.lower_bound
    rw [hb]
    simp only [List.map_cons,List.sum_cons,add_assoc]

/-- Lemma 4.2: any one purely absolutely continuous factor suffices. -/
theorem finite_tensor_pureAC (A : SemiboundedOperator.{u}) (L : List SemiboundedOperator.{u})
    (hAC : A.PureAC ∨ ∃ B ∈ L, B.PureAC) : (SemiboundedOperator.tensorFold A L).PureAC := by
  have hleft (P Q : SemiboundedOperator.{u}) (hP : P.PureAC) : (P.tensor Q).PureAC :=
    Cantor.TensorSpectrum.tensorSum_absolutelyContinuous_of_left P.operator Q.operator
      P.selfAdjoint Q.selfAdjoint hP
  have hright (P Q : SemiboundedOperator.{u}) (hQ : Q.PureAC) : (P.tensor Q).PureAC :=
    Cantor.TensorSpectrum.tensorSum_absolutelyContinuous_of_right P.operator Q.operator
      P.selfAdjoint Q.selfAdjoint hQ
  induction L generalizing A with
  | nil =>
    rcases hAC with hA | ⟨B,hB,_hAC⟩
    · exact hA
    · cases hB
  | cons B L ih =>
    change (SemiboundedOperator.tensorFold (A.tensor B) L).PureAC
    apply ih
    rcases hAC with hA | ⟨C,hC,hAC⟩
    · exact Or.inl (hleft A B hA)
    · rcases List.mem_cons.mp hC with hCB | hCL
      · subst C
        exact Or.inl (hright A B hAC)
      · exact Or.inr ⟨C,hCL,hAC⟩

end CantorPaper

#print axioms CantorPaper.closedTensorSum
#print axioms CantorPaper.closedTensorSum_isSelfAdjoint
#print axioms CantorPaper.closedTensorSum_graph
#print axioms CantorPaper.closedTensorSum_lowerBound
#print axioms CantorPaper.finite_tensor_spectrum
#print axioms CantorPaper.finite_tensor_pureAC

@[expose] public noncomputable section

namespace CantorPaper

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped BoundedContinuousFunction SchwartzMap Laplacian Topology

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual continuum differential operator on genuine complex L²(E). -/
def schrodinger (V : E →ᵇ ℝ) :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Cantor.Operators.schrodinger V

theorem schrodinger_domain (V : E →ᵇ ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    f ∈ (schrodinger E V).domain ↔
      TemperedDistribution.MemSobolev 2 2 (Lp.toTemperedDistribution f) := by rfl

/-- The complete ordinary weak graph of −Δ+V, against every Schwartz test. -/
theorem schrodinger_weak_graph (V : E →ᵇ ℝ) (f g : Lp ℂ 2 (volume : Measure E)) :
    (f,g) ∈ (schrodinger E V).graph ↔
      ∀ phi : 𝓢(E,ℂ),
        (∫ x, phi x * g x) = -(∫ x, (Δ phi) x * f x) +
          ∫ x, ((V x : ℂ) * phi x) * f x :=
  Cantor.Operators.schrodinger_weak_graph E V f g

theorem schrodinger_isSelfAdjoint (V : E →ᵇ ℝ) :
    IsSelfAdjoint (schrodinger E V) := Cantor.Operators.schrodinger_isSelfAdjoint E V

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
            ∃ a ∈ S, energy ∈ Icc a (a + 2*Real.exp (-Real.sqrt (T n))) := by
  obtain ⟨u,hLP,hnorm,hmin,c,hc,T,hTlim,hcover⟩ :=
    Cantor.ThinSpectrum.ManuscriptIteration.exists_thin_spectrum_from_literal_iteration halpha
  refine ⟨u,hLP,hnorm,?_,c,hc,T,fun n => (hcover n).1,hTlim,fun n => ?_⟩
  · simpa only [schrodinger,Cantor.Operators.schrodingerSpectrum,
      Cantor.Operators.realSpectrum_eq_canonical] using hmin
  · simpa only [schrodinger,Cantor.Operators.schrodingerSpectrum,
      Cantor.Operators.realSpectrum_eq_canonical] using (hcover n).2

end CantorPaper

#print axioms CantorPaper.schrodinger
#print axioms CantorPaper.schrodinger_domain
#print axioms CantorPaper.schrodinger_weak_graph
#print axioms CantorPaper.schrodinger_isSelfAdjoint
#print axioms CantorPaper.thin_limit_periodic_spectrum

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
  exact Cantor.ThinSpectrum.SharpBandCount.periodic_band_pair_count V hT hper hR

end CantorPaper

#print axioms CantorPaper.sharp_periodic_band_count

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
  have h := Cantor.ThinSpectrum.eventually_exponentially_thin_periodic_approximation
    V hT hper hepsilon (le_trans (by norm_num : (0:ℝ)≤1) hR.le)
  obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.mp h
  refine ⟨N0,fun N hN => ?_⟩
  simpa only [schrodinger,Cantor.Operators.schrodingerSpectrum,
    Cantor.Operators.realSpectrum_eq_canonical] using hN0 N hN

end CantorPaper

#print axioms CantorPaper.exponentially_thin_periodic_approximation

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



open scoped Pointwise

/-- The independent null-set construction preceding Theorem 3.1.
No logarithmic covering or homogeneity premise is imposed. -/
theorem large_compact_nowhereDense_sum_of_null {D : Set ℝ}
    (hD : IsCompact D) (hnull : volume D=0) {gamma : ℝ}
    (hgamma : 0<gamma) (hgamma1 : gamma<1) :
    ∃ B : Set ℝ,B.Nonempty ∧ IsCompact B ∧ B⊆Icc 0 1 ∧
      ENNReal.ofReal (1-gamma)<volume B ∧ IsNowhereDense (D+B) := by
  exact Cantor.exists_large_compact_nowhereDense_sum_of_null hD hnull hgamma hgamma1

end CantorPaper

#print axioms CantorPaper.large_compact_nowhereDense_sum_of_null

@[expose] public noncomputable section

namespace CantorPaper

open Set MeasureTheory Filter
open scoped BoundedContinuousFunction Topology BigOperators

/-- Full Proposition 4.1 on the original unbounded homogeneous set. -/
theorem inverse_spectral_realization (E : Set ℝ) (hclosed : IsClosed E)
    (hmin : IsLeast E 0) (hunbounded : ¬BddAbove E)
    (hhomogeneous : ∃ kappa : ℝ, 0<kappa ∧ ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgaps : Summable (fun g : ComplementaryGap E => g.val.2-g.val.1)) :
    ∃ w : ℝ→ᵇℝ, BohrAlmostPeriodic w ∧ (∀ f : Lp ℂ 2 (volume:Measure ℝ), ((schrodinger ℝ w).spectralPVM (schrodinger_isSelfAdjoint ℝ w)).diag f ≪ volume) ∧
      (schrodinger ℝ w).realSpectrum=E ∧
      ‖w‖≤∑' g : ComplementaryGap E, (g.val.2-g.val.1) := by
  have h := Cantor.MainAssembly.inverse_realization_statement E hclosed hmin hunbounded
    hhomogeneous hgaps
  simpa only [BohrAlmostPeriodic,Cantor.BohrAlmostPeriodic,Cantor.bcfTranslate,
    Cantor.EuclideanTensor.SchrodingerPureAC,schrodinger,
    Cantor.Operators.schrodingerSpectrum,Cantor.Operators.realSpectrum_eq_canonical,
    ComplementaryGap,Cantor.MainAssembly.ComplementaryGap,
    Cantor.MainAssembly.ComplementaryGap.width,Cantor.MainAssembly.ComplementaryGap.left,
    Cantor.MainAssembly.ComplementaryGap.right] using! h

/-- Full Theorem 1.1 with the literal repeated-coordinate potential. -/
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
  obtain ⟨u,w,C,hLP,hwAP,hVAP,hnorm,hspec,hAC,hC⟩ :=
    Cantor.MainAssembly.main_construction_from_inverse_proof
      Cantor.MainAssembly.inverse_realization_statement hk heta hepsilon hepsilon1
  refine ⟨u,w,Cantor.repeatedSeparatedPotential u w k,C,?_,?_,?_,hnorm,
    Cantor.repeatedSeparatedPotential_apply u w k,?_,?_,hC⟩
  · simpa only [LimitPeriodic,Cantor.LimitPeriodic] using! hLP
  · simpa only [BohrAlmostPeriodic,Cantor.BohrAlmostPeriodic,Cantor.bcfTranslate] using! hwAP
  · simpa only [BohrAlmostPeriodic,Cantor.BohrAlmostPeriodic,Cantor.bcfTranslate] using! hVAP
  · simpa only [schrodinger,Cantor.Operators.schrodingerSpectrum,
      Cantor.Operators.realSpectrum_eq_canonical] using! hspec
  · simpa only [Cantor.EuclideanTensor.SchrodingerPureAC,schrodinger] using! hAC

end CantorPaper

#print axioms CantorPaper.inverse_spectral_realization
#print axioms CantorPaper.cantor_spectrum_and_half_line
