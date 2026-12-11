module

public import Cantor.InverseSpectral.Comb.Domain
public import Mathlib.Topology.MetricSpace.PiNat

/-! # Actual local stability of finite comb domains

When finitely many slit positions and heights converge, every point of
the limiting open comb has a fixed ball contained in all sufficiently
late combs. This is derived from the actual slit inequalities, not a
domain-convergence hypothesis.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric
open scoped Topology

abbrev finiteCombParameters (N : ℕ) := (Fin N → ℝ) × (Fin N → ℝ)

def finiteCombAdmissible {N : ℕ} (p : finiteCombParameters N) (z : ℂ) : Prop :=
  0 < z.re ∧ 0 < z.im ∧ ∀ j, z.re ≠ p.1 j ∨ p.2 j < z.im

theorem isOpen_finiteCombAdmissible (N : ℕ) :
    IsOpen {q : finiteCombParameters N × ℂ | finiteCombAdmissible q.1 q.2} := by
  have hr : Continuous (fun q : finiteCombParameters N × ℂ => q.2.re) := by fun_prop
  have hi : Continuous (fun q : finiteCombParameters N × ℂ => q.2.im) := by fun_prop
  have hp (j : Fin N) : Continuous (fun q : finiteCombParameters N × ℂ => q.1.1 j) := by fun_prop
  have hh (j : Fin N) : Continuous (fun q : finiteCombParameters N × ℂ => q.1.2 j) := by fun_prop
  simp only [finiteCombAdmissible,Set.setOf_and,Set.setOf_forall,Set.setOf_or]
  exact (isOpen_lt continuous_const hr).inter
    ((isOpen_lt continuous_const hi).inter
      (isOpen_iInter_of_finite (fun j =>
        (isClosed_eq hr (hp j)).isOpen_compl.union (isOpen_lt (hh j) hi))))

theorem finiteCombAdmissible_iff {N : ℕ} (D : Comb.Data (Fin N)) (z : ℂ) :
    finiteCombAdmissible (D.position,D.height) z ↔ z ∈ D.domain := by
  constructor
  · rintro ⟨hr,hi,h⟩
    exact ⟨hr,hi,fun j hj => (h j).resolve_left (not_not.mpr hj)⟩
  · rintro ⟨hr,hi,h⟩
    refine ⟨hr,hi,fun j => ?_⟩
    by_cases hj : z.re = D.position j
    · exact Or.inr (h j hj)
    · exact Or.inl hj

theorem eventually_ball_subset_finiteComb_domain {N : ℕ}
    (D : ℕ → Comb.Data (Fin N)) (Q : Comb.Data (Fin N))
    (hposition : ∀ j, Tendsto (fun n => (D n).position j) atTop (𝓝 (Q.position j)))
    (hheight : ∀ j, Tendsto (fun n => (D n).height j) atTop (𝓝 (Q.height j)))
    {z : ℂ} (hz : z ∈ Q.domain) :
    ∃ r > 0, ∀ᶠ n in atTop, ball z r ⊆ (D n).domain := by
  have hp : Tendsto (fun n => ((D n).position,(D n).height)) atTop
      (𝓝 (Q.position,Q.height)) :=
    (tendsto_pi_nhds.mpr hposition).prodMk_nhds (tendsto_pi_nhds.mpr hheight)
  have hmem : ((Q.position,Q.height),z) ∈
      {q : finiteCombParameters N × ℂ | finiteCombAdmissible q.1 q.2} :=
    (finiteCombAdmissible_iff Q z).mpr hz
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (isOpen_finiteCombAdmissible N)
    ((Q.position,Q.height),z) hmem
  refine ⟨r,hr,?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hp) r hr] with n hn w hw
  apply (finiteCombAdmissible_iff (D n) w).mp
  change (((D n).position,(D n).height),w) ∈
    {q : finiteCombParameters N × ℂ | finiteCombAdmissible q.1 q.2}
  apply hball
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt hn hw

#print axioms isOpen_finiteCombAdmissible
#print axioms finiteCombAdmissible_iff
#print axioms eventually_ball_subset_finiteComb_domain

end Cantor.InverseSpectral.Comb
