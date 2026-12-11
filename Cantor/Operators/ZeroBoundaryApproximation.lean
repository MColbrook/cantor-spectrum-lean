module

public import Cantor.Operators.ZeroBoundaryEnergy
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Quantitative strong approximation by actual zero-boundary tests -/

@[expose] public noncomputable section

namespace Cantor.Operators

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_sq_test_le {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    (w : 𝓓(Ω,ℝ)) {B : ℝ} (hB : 0≤B) (hbound : ∀x,|w x|≤B) :
    (∫x,(w x)^2)≤B^2*volume.real (Ω : Set E) := by
  letI : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hw : Integrable (fun x=>(w x)^2) := by
    apply (w.continuous.pow 2).integrable_of_hasCompactSupport
    apply w.hasCompactSupport.mono'
    intro x hx
    apply subset_tsupport
    intro hzero
    exact hx (show (w x)^2=0 by rw [hzero,zero_pow (by decide : 2≠0)])
  have hdom : Integrable ((Ω : Set E).indicator (fun _ : E=>B^2)) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mpr (integrable_const _)
  have hle := integral_mono hw hdom (fun x=>by
    by_cases hx : x∈Ω
    · rw [Set.indicator_of_mem hx]
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (w x)) hB).mpr (hbound x)
    · simp only [w.zero_on_compl hx,Pi.zero_apply,zero_pow (by decide : 2≠0),
        Set.indicator_of_notMem hx,le_rfl])
  simpa only [integral_indicator Ω.isOpen.measurableSet,integral_const,Measure.real,
    smul_eq_mul,mul_comm,Measure.restrict_apply_univ] using hle

theorem gradient_zeroBoundaryTest_sub {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0)
    {epsilon delta : ℝ} (hepsilon : 0<epsilon) (hdelta : 0<delta)
    {x : E} (hx : x∈Ω) :
    ∇ ((zeroBoundaryTest Ω hb u hu hc hzero epsilon hepsilon-
      zeroBoundaryTest Ω hb u hu hc hzero delta hdelta : 𝓓(Ω,ℝ)) : E→ℝ) x=
      (zeroTruncationSlope epsilon (u x)-zeroTruncationSlope delta (u x)) • ∇ u x := by
  change ∇ (zeroBoundaryTruncation Ω u epsilon-zeroBoundaryTruncation Ω u delta) x=_
  have hε := (zeroBoundaryTruncation_spec hb hu hc hzero hepsilon).1
  have hδ := (zeroBoundaryTruncation_spec hb hu hc hzero hdelta).1
  rw [gradient_sub (hε.contDiffAt.differentiableAt (by simp))
      (hδ.contDiffAt.differentiableAt (by simp)),
    gradient_zeroBoundaryTruncation hu epsilon hx,gradient_zeroBoundaryTruncation hu delta hx,
    sub_smul]

theorem zeroBoundaryTest_sub_bound {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0)
    {epsilon delta : ℝ} (hepsilon : 0<epsilon) (hle : epsilon≤delta) :
    ∀x,|((zeroBoundaryTest Ω hb u hu hc hzero epsilon hepsilon-
      zeroBoundaryTest Ω hb u hu hc hzero delta (hepsilon.trans_le hle) : 𝓓(Ω,ℝ)) : E→ℝ) x|≤4*delta := by
  intro x
  by_cases hx : x∈Ω
  · change |zeroBoundaryTruncation Ω u epsilon x-zeroBoundaryTruncation Ω u delta x|≤4*delta
    rw [zeroBoundaryTruncation_eq hx,zeroBoundaryTruncation_eq hx]
    exact zeroTruncation_sub_le hepsilon hle (u x)
  · change |zeroBoundaryTruncation Ω u epsilon x-zeroBoundaryTruncation Ω u delta x|≤4*delta
    simp only [zeroBoundaryTruncation,if_neg hx,sub_self,abs_zero]
    have hdelta : 0<delta := hepsilon.trans_le hle
    positivity

theorem integral_sq_gradient_zeroBoundaryTest_sub_le {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) (hf : IntegrableOn (Δ u) (Ω : Set E))
    {epsilon delta : ℝ} (hepsilon : 0<epsilon) (hle : epsilon≤delta) :
    (∫x,‖∇ ((zeroBoundaryTest Ω hb u hu hc hzero epsilon hepsilon-
      zeroBoundaryTest Ω hb u hu hc hzero delta (hepsilon.trans_le hle) : 𝓓(Ω,ℝ)) : E→ℝ) x‖^2)
      ≤4*delta*(∫x in Ω,|Δ u x|) := by
  have hdelta : 0<delta := hepsilon.trans_le hle
  apply integral_sq_gradient_test_le hu hf
    (zeroBoundaryTest Ω hb u hu hc hzero epsilon hepsilon-
      zeroBoundaryTest Ω hb u hu hc hzero delta (hepsilon.trans_le hle))
    (d := fun x=>zeroTruncationSlope epsilon (u x)-zeroTruncationSlope delta (u x))
  · intro x hx
    exact gradient_zeroBoundaryTest_sub hb hu hc hzero hepsilon (hepsilon.trans_le hle) hx
  · intro x _
    exact ⟨(zeroTruncationSlope_sub_bounds hepsilon hle (u x)).1,
      (zeroTruncationSlope_sub_bounds hepsilon hle (u x)).2.1⟩
  · positivity
  · exact zeroBoundaryTest_sub_bound hb hu hc hzero hepsilon hle

#print axioms integral_sq_test_le
#print axioms gradient_zeroBoundaryTest_sub
#print axioms zeroBoundaryTest_sub_bound
#print axioms integral_sq_gradient_zeroBoundaryTest_sub_le

end Cantor.Operators

