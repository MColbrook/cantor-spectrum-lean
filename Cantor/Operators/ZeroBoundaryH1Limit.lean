module

public import Cantor.Operators.ZeroBoundaryH1
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-! # Constructed actual H¹₀ representative of classical zero boundary data

The genuine compact tests form a strong H¹₀ Cauchy sequence by the proved
energy estimate. Completeness supplies its actual Sobolev limit. Actual
pointwise convergence and uniqueness in measure identify its L² value
with the original classical function. No trace theorem is assumed.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 2000000

namespace Cantor.Operators

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def zeroBoundaryRate (n : ℕ) : ℝ := 1/((n : ℝ)+1)

theorem zeroBoundaryRate_pos (n : ℕ) : 0<zeroBoundaryRate n := by unfold zeroBoundaryRate;positivity

theorem zeroBoundaryRate_antitone : Antitone zeroBoundaryRate := by
  intro n m hnm
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right hnm 1

theorem tendsto_zeroBoundaryRate : Tendsto zeroBoundaryRate atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem cauchySeq_zeroBoundarySobolev {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) (hf : IntegrableOn (Δ u) (Ω : Set E)) :
    CauchySeq (fun n=>zeroBoundarySobolev Ω hb u hu hc hzero
      (zeroBoundaryRate n) (zeroBoundaryRate_pos n)) := by
  have hB : Tendsto (fun n=>(4*zeroBoundaryRate n)^2*volume.real (Ω : Set E)+
      4*zeroBoundaryRate n*(∫x in Ω,|Δ u x|)) atTop (𝓝 0) := by
    convert (((tendsto_zeroBoundaryRate.const_mul 4).pow 2).mul_const (volume.real (Ω : Set E))).add
      ((tendsto_zeroBoundaryRate.const_mul 4).mul_const (∫x in Ω,|Δ u x|)) using 1 <;> simp
  apply Metric.cauchySeq_iff'.mpr
  intro eta heta
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds (sq_pos_of_pos heta)))
  refine ⟨N,fun n hn=>?_⟩
  have hest := norm_sq_zeroBoundarySobolev_sub_le hb hu hc hzero hf
    (zeroBoundaryRate_pos n) (zeroBoundaryRate_antitone hn)
  have hsmall := hN N le_rfl
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (zeroBoundarySobolev Ω hb u hu hc hzero (zeroBoundaryRate n)
    (zeroBoundaryRate_pos n)-zeroBoundarySobolev Ω hb u hu hc hzero (zeroBoundaryRate N)
      (zeroBoundaryRate_pos N))]

theorem tendsto_zeroBoundaryTest_value {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) {x : E} (hx : x∈Ω) :
    Tendsto (fun n=>zeroBoundaryTest Ω hb u hu hc hzero (zeroBoundaryRate n)
      (zeroBoundaryRate_pos n) x) atTop (𝓝 (u x)) := by
  apply Metric.tendsto_atTop.mpr
  intro eta heta
  have hrate : Tendsto (fun n=>2*zeroBoundaryRate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_zeroBoundaryRate.const_mul 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hrate.eventually (gt_mem_nhds heta))
  refine ⟨N,fun n hn=>?_⟩
  rw [Real.dist_eq]
  change |zeroBoundaryTruncation Ω u (zeroBoundaryRate n) x-u x|<eta
  rw [zeroBoundaryTruncation_eq hx]
  exact (zeroTruncation_error_le (zeroBoundaryRate_pos n) (u x)).trans_lt (hN n hn)

/-- An actual smooth function, continuous and zero on the classical boundary
of a bounded open set with L¹ Laplacian, has a genuine H¹₀ representative. -/
theorem exists_W1p0_of_classical_zero_boundary {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) (hf : IntegrableOn (Δ u) (Ω : Set E)) :
    ∃ U : W1p0 volume Ω 2,
      W1p.value (U : W1p volume Ω 2)=ᵐ[volume.restrict (Ω : Set E)] u := by
  letI : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let q := fun n=>zeroBoundarySobolev Ω hb u hu hc hzero (zeroBoundaryRate n) (zeroBoundaryRate_pos n)
  let phi := fun n=>zeroBoundaryTest Ω hb u hu hc hzero (zeroBoundaryRate n) (zeroBoundaryRate_pos n)
  obtain ⟨U,hU⟩ := cauchySeq_tendsto_of_complete (cauchySeq_zeroBoundarySobolev hb hu hc hzero hf)
  have hpoint : ∀ᵐx ∂volume.restrict (Ω : Set E),Tendsto (fun n=>phi n x) atTop (𝓝 (u x)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact tendsto_zeroBoundaryTest_value hb hu hc hzero hx
  have hmeasure : TendstoInMeasure (volume.restrict (Ω : Set E)) (fun n=>(phi n : E→ℝ)) atTop u :=
    tendstoInMeasure_of_tendsto_ae (fun n=>(phi n).continuous.aestronglyMeasurable) hpoint
  let T : W1p0 volume Ω 2→L[ℝ]Lp ℝ 2 (volume.restrict (Ω : Set E)) := W1p0.valueL
  have hL2 : Tendsto (fun n=>T (q n)) atTop (𝓝 (T U)) := T.continuous.tendsto U |>.comp hU
  have hmeasureU := tendstoInMeasure_of_tendsto_Lp hL2
  have hae : ∀n,(T (q n) : E→ℝ)=ᵐ[volume.restrict (Ω : Set E)] (phi n : E→ℝ) := by
    intro n
    dsimp only [T]
    rw [W1p0.valueL_apply]
    exact W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (phi n)
  have hmeasureU' : TendstoInMeasure (volume.restrict (Ω : Set E))
      (fun n=>(phi n : E→ℝ)) atTop (T U) := hmeasureU.congr hae Filter.EventuallyEq.rfl
  refine ⟨U,?_⟩
  have hfinal := tendstoInMeasure_ae_unique hmeasureU' hmeasure
  dsimp only [T] at hfinal
  rw [W1p0.valueL_apply] at hfinal
  exact hfinal

#print axioms zeroBoundaryRate_pos
#print axioms zeroBoundaryRate_antitone
#print axioms tendsto_zeroBoundaryRate
#print axioms cauchySeq_zeroBoundarySobolev
#print axioms tendsto_zeroBoundaryTest_value
#print axioms exists_W1p0_of_classical_zero_boundary

end Cantor.Operators
