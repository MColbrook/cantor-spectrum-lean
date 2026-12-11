module

public import Cantor.Operators.ZeroBoundaryTests
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Actual compact-test energy inequality near a zero boundary

Compact Green integration by parts is applied to genuine smooth test
functions, with the original function smooth only inside the actual domain.
A derivative coefficient between zero and one controls the test gradient
energy by the actual L¹ forcing. All integrability is proved explicitly.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The compact test-gradient pairing is genuinely integrable even though
u need not be smooth away from the test support. -/
theorem integrable_inner_gradient_test {Ω : Opens E} {u : E→ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (w : 𝓓(Ω,ℝ)) :
    Integrable (fun x=>⟪∇ u x,∇ (w : E→ℝ) x⟫_ℝ) := by
  obtain ⟨u1,hu1,_,heq⟩ := w.hasCompactSupport.isCompact.exists_contDiff_eventuallyEq 2
    (fun x hx=>(hu.contDiffAt (Ω.isOpen.mem_nhds (w.tsupport_subset hx))).of_le (by simp))
  have heqpair : (fun x=>⟪∇ u x,∇ (w : E→ℝ) x⟫_ℝ)=
      (fun x=>⟪∇ u1 x,∇ (w : E→ℝ) x⟫_ℝ) := by
    funext x
    by_cases hx : x∈tsupport (w : E→ℝ)
    · rw [← (heq x hx).gradient_eq]
    · simp only [gradient_of_notMem_tsupport hx,inner_zero_right]
  rw [heqpair]
  have hc : Continuous (fun x=>⟪∇ u1 x,∇ (w : E→ℝ) x⟫_ℝ) :=
    (hu1.continuous_gradient (by norm_num)).inner (w.contDiff.continuous_gradient (by simp))
  exact hc.integrable_of_hasCompactSupport
    (w.hasCompactSupport.mono_of_forall_gradient (fun x _ hx=>by simp [hx]))

theorem integrable_sq_gradient_test {Ω : Opens E} (w : 𝓓(Ω,ℝ)) :
    Integrable (fun x=>‖∇ (w : E→ℝ) x‖^2) :=
  ((w.contDiff.continuous_gradient (by simp)).norm.pow 2).integrable_of_hasCompactSupport
    (w.hasCompactSupport.mono_of_forall_gradient (fun x _ hx=>by simp [hx]))

/-- A genuine test with gradient d times the actual gradient of u, where
0<=d<=1, satisfies the actual energy bound. This statement has no unproved
trace or distributional integration premise. -/
theorem integral_sq_gradient_test_le {Ω : Opens E} {u : E→ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hf : IntegrableOn (Δ u) (Ω : Set E))
    (w : 𝓓(Ω,ℝ)) {d : E→ℝ}
    (hgrad : ∀x∈Ω,∇ (w : E→ℝ) x=d x • ∇ u x)
    (hd : ∀x∈Ω,0≤d x ∧ d x≤1) {B : ℝ} (hB : 0≤B)
    (hbound : ∀x,|w x|≤B) :
    (∫x,‖∇ (w : E→ℝ) x‖^2)≤B*(∫x in Ω,|Δ u x|) := by
  have hpoint : ∀x,‖∇ (w : E→ℝ) x‖^2≤⟪∇ u x,∇ (w : E→ℝ) x⟫_ℝ := by
    intro x
    by_cases hx : x∈Ω
    · rw [hgrad x hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hd x hx).1,
        mul_pow,real_inner_smul_right,real_inner_self_eq_norm_sq]
      have hs : (d x)^2≤d x := by nlinarith [(hd x hx).1,(hd x hx).2]
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg ‖∇ u x‖)
    · rw [gradient_of_notMem_tsupport (fun hxS=>hx (w.tsupport_subset hxS))]
      simp
  have henergy := integral_mono (integrable_sq_gradient_test w)
    (integrable_inner_gradient_test hu w) hpoint
  have hIBP := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun x hx=>(hu.contDiffAt (Ω.isOpen.mem_nhds (w.tsupport_subset hx))).of_le (by simp))
    (w.contDiff.of_le (by simp)) w.hasCompactSupport
  rw [hIBP] at henergy
  have hfi : Integrable ((Ω : Set E).indicator (Δ u)) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mpr hf
  have hprod : Integrable (fun x=>w x*Δ u x) := by
    have hi := hfi.bdd_mul w.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using hbound x))
    convert hi using 1
    funext x
    by_cases hx : x∈Ω
    · rw [Set.indicator_of_mem hx]
    · simp only [w.zero_on_compl hx,Pi.zero_apply,zero_mul]
  have hdom : Integrable (fun x=>B*((Ω : Set E).indicator (fun x=>|Δ u x|)) x) :=
    ((integrable_indicator_iff Ω.isOpen.measurableSet).mpr hf.norm).const_mul B
  have hprodle : (∫x,|w x*Δ u x|)≤B*(∫x in Ω,|Δ u x|) := by
    have hm := integral_mono hprod.norm hdom (fun x=>by
      by_cases hx : x∈Ω
      · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
      · simp only [w.zero_on_compl hx,Pi.zero_apply,zero_mul,norm_zero,Set.indicator_of_notMem hx,mul_zero,le_rfl])
    simpa only [Real.norm_eq_abs,integral_const_mul,integral_indicator Ω.isOpen.measurableSet] using hm
  have habs : |∫x,w x*Δ u x|≤∫x,|w x*Δ u x| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x=>w x*Δ u x)
  exact henergy.trans ((neg_le_abs _).trans (habs.trans hprodle))

#print axioms integrable_inner_gradient_test
#print axioms integrable_sq_gradient_test
#print axioms integral_sq_gradient_test_le

end Cantor.Operators


