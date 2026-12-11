module

public import Cantor.InverseSpectral.Comb.VaryingFinite.OriginLimit

/-! # The physical budget and actual base convergence force origin normalization

Finitely many limiting positive bases have a common positive lower
bound. Their genuine convergence gives eventual common lower and upper
bounds. The proved physical endpoint localization then gives one common
Pick support radius. Passing the actual finite inverse-origin modulus
to the genuine normal limit discharges its origin normalization.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators

theorem exists_positive_below_finite_positions {N : ℕ} (Q : Comb.Data (Fin N)) :
    ∃ R > 0, ∀ j, R < Q.position j := by
  have aux (S : Finset (Fin N)) : ∃ R > 0, ∀ j ∈ S, R < Q.position j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert j S hj ih =>
      obtain ⟨R,hR,hS⟩ := ih
      refine ⟨min R (Q.position j/2),lt_min hR (half_pos (Q.position_pos j)),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with hkj | hk
      · rw [hkj]
        exact (min_le_right _ _).trans_lt (by linarith [Q.position_pos j])
      · exact (min_le_left _ _).trans_lt (hS k hk)
  obtain ⟨R,hR,hbelow⟩ := aux Finset.univ
  exact ⟨R,hR,fun j => hbelow j (Finset.mem_univ j)⟩

theorem exists_eventual_uniform_pick_support {N : ℕ}
    (D : ℕ → Realization.FiniteGapData N) (Q : Comb.Data (Fin N)) {G : ℝ}
    (hG : ∀ n, (∑ j : Fin N, ((D n).right j-(D n).left j)) ≤ G)
    (hposition : ∀ j, Tendsto (fun n => (D n).finiteSlitBase j) atTop (𝓝 (Q.position j))) :
    ∃ R S : ℝ, 0 < R ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n →
      (D n).pickSupportRadius ≤ S ∧ ∀ j, R < (D n).finiteSlitBase j := by
  obtain ⟨R,hR,hbelow⟩ := exists_positive_below_finite_positions Q
  let U : ℝ := (∑ j : Fin N, Q.position j)+1
  have hU (j : Fin N) : Q.position j < U := by
    have h := Finset.single_le_sum (fun k _ => (Q.position_pos k).le) (Finset.mem_univ j)
    dsimp only [U]
    linarith
  have hevent : ∀ᶠ n in atTop, ∀ j, R < (D n).finiteSlitBase j ∧ (D n).finiteSlitBase j < U := by
    apply Filter.eventually_all.mpr
    intro j
    exact (hposition j).eventually (Ioo_mem_nhds (hbelow j) (hU j))
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp hevent
  let B : ℝ := (U+(N:ℝ)*Real.sqrt G)^2+G
  let S : ℝ := 1+(N:ℝ)*B
  refine ⟨R,S,hR,n0,fun n hn => ⟨?_,fun j => (hn0 n hn j).1⟩⟩
  have hb (j : Fin N) : (D n).right j ≤ B :=
    (D n).right_le_uniform_base_genus_budget (hG n) (fun j => (hn0 n hn j).2.le) j
  have hsum : (∑ j : Fin N, (D n).right j) ≤ (N:ℝ)*B := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => B) (fun j _ => hb j))
  dsimp only [Realization.FiniteGapData.pickSupportRadius,S]
  linarith

theorem actual_budgeted_limit_inverse_origin {N : ℕ}
    (D : ℕ → Realization.FiniteGapData N) (Q : Comb.Data (Fin N)) {A : ℂ → ℂ} {G : ℝ}
    (hG : ∀ n, (∑ j : Fin N, ((D n).right j-(D n).left j)) ≤ G)
    (hposition : ∀ j, Tendsto (fun n => (D n).finiteSlitBase j) atTop (𝓝 (Q.position j)))
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension)
      A atTop upperHalfPlaneSet)
    (hAU : BijOn A upperHalfPlaneSet Q.domain)
    (hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, A z = v) :
    Tendsto (invFunOn A upperHalfPlaneSet) (𝓝[Q.domain] (0:ℂ)) (𝓝 0) := by
  obtain ⟨R,S,hR,n0,hbounds⟩ := exists_eventual_uniform_pick_support D Q hG hposition
  have hs : StrictMono (fun n : ℕ => n+n0) := fun a b hab => Nat.add_lt_add_right hab n0
  exact actual_limit_inverse_origin (fun n => D (n+n0)) Q hR
    (fun n => hG (n+n0)) (fun n => (hbounds _ (Nat.le_add_left _ _)).1)
    (fun n => (hbounds _ (Nat.le_add_left _ _)).2)
    (locallyUniform_subsequence hconv hs.tendsto_atTop) hAU hnc

#print axioms exists_positive_below_finite_positions
#print axioms exists_eventual_uniform_pick_support
#print axioms actual_budgeted_limit_inverse_origin

end Cantor.InverseSpectral.Comb
