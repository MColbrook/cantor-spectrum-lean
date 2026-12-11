module

public import Cantor.InverseSpectral.InfiniteAbel.AngularDivisors
public import Mathlib.Topology.Sequences

/-! # Actual compactness turns finite-coordinate solvability into surjectivity

Each finite stage solves the first finitely many target coordinates.
Uniform convergence in every target coordinate and genuine sequential
compactness of the source identify a convergent subsequence's image with
the whole prescribed target. No inverse modulus or injectivity is used.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter Set
open scoped Topology

theorem surjective_of_finite_coordinate_solutions
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [MetricSpace Z] {A : X → (ℕ → Z)} (hA : Continuous A) (F : ℕ → X → (ℕ → Z))
    (hfinite : ∀ N : ℕ, ∀ t : ℕ → Z, ∃ x : X, ∀ k : ℕ, k < N → F N x k = t k)
    (hconv : ∀ k : ℕ, TendstoUniformly (fun N x => F N x k) (fun x => A x k) atTop) :
    Function.Surjective A := by
  intro t
  choose x hx using fun N => hfinite N t
  obtain ⟨y, _, phi, hphi, hlim⟩ :=
    (isCompact_univ : IsCompact (univ : Set X)).isSeqCompact (fun N => mem_univ (x N))
  refine ⟨y, funext (fun k => ?_)⟩
  have hAk : Continuous (fun w : X => A w k) := (continuous_apply k).comp hA
  have hactual : Tendsto (fun n => A (x (phi n)) k) atTop (𝓝 (A y k)) :=
    hAk.continuousAt.tendsto.comp hlim
  have htarget : Tendsto (fun n => A (x (phi n)) k) atTop (𝓝 (t k)) := by
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    have hsmall := hphi.tendsto_atTop.eventually
      (Metric.tendstoUniformly_iff.mp (hconv k) epsilon hepsilon)
    filter_upwards [hsmall, hphi.tendsto_atTop.eventually_gt_atTop k] with n hn hkn
    rw [← hx (phi n) k hkn]
    exact hn (x (phi n))
  exact tendsto_nhds_unique hactual htarget

#print axioms surjective_of_finite_coordinate_solutions

end Cantor.InverseSpectral.InfiniteAbel
