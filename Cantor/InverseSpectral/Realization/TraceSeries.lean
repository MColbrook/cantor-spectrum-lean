module

public import Cantor.TraceBounds
public import Cantor.InverseSpectral.Realization.CompactFlow
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Uniform convergence of the Dirichlet trace series

These constructions perform the trace-series steps of the corrected
Gesztesy--Yuditskii approximation in the Banach space of bounded continuous
real functions, hence uniformly on the entire real line. They do not promote
pointwise convergence of divisor trajectories to uniform convergence.

Attribution: the summable-majorant and series-limit arguments reuse Mathlib's
`Summable.of_norm_bounded`, `tsum_of_norm_bounded`, and Tannery's theorem
`tendsto_tsum_of_dominated_convergence`, together with continuous evaluation.
The scalar gap estimate reuses `Cantor.trace_term_bound`.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction

/-- A continuous Dirichlet divisor inside one closed gap gives an actual
bounded continuous real trace summand. -/
noncomputable def divisorTraceTerm (a b : ℝ) (mu : ℝ → ℝ)
    (hc : Continuous mu) (ha : ∀ x, a ≤ mu x) (hb : ∀ x, mu x ≤ b) : ℝ →ᵇ ℝ where
  toFun x := a+b-2*mu x
  continuous_toFun := (continuous_const.add continuous_const).sub (continuous_const.mul hc)
  map_bounded' := by
    refine ⟨2*(b-a), fun x y => ?_⟩
    calc
      dist (a+b-2*mu x) (a+b-2*mu y) ≤ |a+b-2*mu x|+|a+b-2*mu y| := by
        simpa only [Real.dist_eq, sub_zero, zero_sub, abs_neg] using
          dist_triangle (a+b-2*mu x) 0 (a+b-2*mu y)
      _ ≤ 2*(b-a) := by
        have hx := trace_term_bound (ha x) (hb x)
        have hy := trace_term_bound (ha y) (hb y)
        linarith

@[simp] theorem divisorTraceTerm_apply (a b : ℝ) (mu : ℝ → ℝ)
    (hc : Continuous mu) (ha : ∀ x, a ≤ mu x) (hb : ∀ x, mu x ≤ b) (x : ℝ) :
    divisorTraceTerm a b mu hc ha hb x = a+b-2*mu x := rfl

theorem norm_divisorTraceTerm_le (a b : ℝ) (mu : ℝ → ℝ)
    (hc : Continuous mu) (ha : ∀ x, a ≤ mu x) (hb : ∀ x, mu x ≤ b) :
    ‖divisorTraceTerm a b mu hc ha hb‖ ≤ b-a := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  simpa only [divisorTraceTerm_apply, Real.norm_eq_abs] using trace_term_bound (ha x) (hb x)

/-- Summability in the actual supremum-norm Banach space, rather than only
pointwise summability of the trace formula. -/
theorem summable_divisorTraceTerm (a b : ℕ → ℝ) (mu : ℕ → ℝ → ℝ)
    (hc : ∀ j, Continuous (mu j)) (ha : ∀ j x, a j ≤ mu j x)
    (hb : ∀ j x, mu j x ≤ b j) (hg : Summable fun j => b j-a j) :
    Summable fun j => divisorTraceTerm (a j) (b j) (mu j) (hc j) (ha j) (hb j) :=
  hg.of_norm_bounded fun j => norm_divisorTraceTerm_le (a j) (b j) (mu j) (hc j) (ha j) (hb j)

/-- The trace series as an actual bounded continuous real potential. Its
spectral interpretation must be supplied by the analytic realization proof. -/
noncomputable def divisorTracePotential (a b : ℕ → ℝ) (mu : ℕ → ℝ → ℝ)
    (hc : ∀ j, Continuous (mu j)) (ha : ∀ j x, a j ≤ mu j x)
    (hb : ∀ j x, mu j x ≤ b j) : ℝ →ᵇ ℝ :=
  ∑' j, divisorTraceTerm (a j) (b j) (mu j) (hc j) (ha j) (hb j)

theorem divisorTracePotential_apply (a b : ℕ → ℝ) (mu : ℕ → ℝ → ℝ)
    (hc : ∀ j, Continuous (mu j)) (ha : ∀ j x, a j ≤ mu j x)
    (hb : ∀ j x, mu j x ≤ b j) (hg : Summable fun j => b j-a j) (x : ℝ) :
    divisorTracePotential a b mu hc ha hb x = ∑' j, (a j+b j-2*mu j x) := by
  exact (BoundedContinuousFunction.evalCLM ℝ x).map_tsum
    (summable_divisorTraceTerm a b mu hc ha hb hg)

theorem norm_divisorTracePotential_le (a b : ℕ → ℝ) (mu : ℕ → ℝ → ℝ)
    (hc : ∀ j, Continuous (mu j)) (ha : ∀ j x, a j ≤ mu j x)
    (hb : ∀ j x, mu j x ≤ b j) (hg : Summable fun j => b j-a j) :
    ‖divisorTracePotential a b mu hc ha hb‖ ≤ ∑' j, (b j-a j) :=
  tsum_of_norm_bounded hg.hasSum fun j =>
    norm_divisorTraceTerm_le (a j) (b j) (mu j) (hc j) (ha j) (hb j)

/-- Quantitative whole-line uniform tail bound for the constructed trace. -/
theorem divisorTracePotential_tail_bound (a b : ℕ → ℝ) (mu : ℕ → ℝ → ℝ)
    (hc : ∀ j, Continuous (mu j)) (ha : ∀ j x, a j ≤ mu j x)
    (hb : ∀ j x, mu j x ≤ b j) (hg : Summable fun j => b j-a j) (N : ℕ) :
    ‖divisorTracePotential a b mu hc ha hb -
      ∑ j ∈ Finset.range N, divisorTraceTerm (a j) (b j) (mu j) (hc j) (ha j) (hb j)‖ ≤
        ∑' j, (b (j+N)-a (j+N)) := by
  have hs := summable_divisorTraceTerm a b mu hc ha hb hg
  have heq := hs.sum_add_tsum_nat_add N
  have hsub : divisorTracePotential a b mu hc ha hb -
      ∑ j ∈ Finset.range N, divisorTraceTerm (a j) (b j) (mu j) (hc j) (ha j) (hb j) =
      ∑' j, divisorTraceTerm (a (j+N)) (b (j+N)) (mu (j+N)) (hc (j+N)) (ha (j+N)) (hb (j+N)) := by
    rw [sub_eq_iff_eq_add]
    exact heq.symm.trans (add_comm _ _)
  rw [hsub]
  exact tsum_of_norm_bounded ((summable_nat_add_iff N).mpr hg).hasSum
    fun j => norm_divisorTraceTerm_le _ _ _ _ _ _

theorem divisorTracePotential_tendsto (a b : ℕ → ℝ) (mu : ℕ → ℝ → ℝ)
    (hc : ∀ j, Continuous (mu j)) (ha : ∀ j x, a j ≤ mu j x)
    (hb : ∀ j x, mu j x ≤ b j) (hg : Summable fun j => b j-a j) :
    Tendsto (fun N => ∑ j ∈ Finset.range N,
      divisorTraceTerm (a j) (b j) (mu j) (hc j) (ha j) (hb j))
      atTop (𝓝 (divisorTracePotential a b mu hc ha hb)) :=
  (summable_divisorTraceTerm a b mu hc ha hb hg).hasSum.tendsto_sum_nat

/-- Dominated convergence for finite-band trace approximations in the actual
supremum norm. Every individual summand must converge in that norm. This
explicitly forbids the incorrect replacement by pointwise-in-x convergence. -/
theorem tendsto_trace_approximations {f : ℕ → ℕ → ℝ →ᵇ ℝ} {g : ℕ → ℝ →ᵇ ℝ}
    {bound : ℕ → ℝ} (hbound : Summable bound)
    (hlim : ∀ j, Tendsto (fun N => f N j) atTop (𝓝 (g j)))
    (hmajorant : ∀ N j, ‖f N j‖ ≤ bound j) :
    Tendsto (fun N => ∑' j, f N j) atTop (𝓝 (∑' j, g j)) :=
  tendsto_tsum_of_dominated_convergence hbound hlim (Eventually.of_forall hmajorant)

#print axioms divisorTraceTerm_apply
#print axioms norm_divisorTraceTerm_le
#print axioms summable_divisorTraceTerm
#print axioms divisorTracePotential_apply
#print axioms norm_divisorTracePotential_le
#print axioms divisorTracePotential_tail_bound
#print axioms divisorTracePotential_tendsto
#print axioms tendsto_trace_approximations

end Cantor.InverseSpectral.Realization
