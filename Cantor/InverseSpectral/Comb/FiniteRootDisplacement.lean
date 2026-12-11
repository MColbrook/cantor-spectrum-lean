module

public import Cantor.InverseSpectral.Comb.FiniteEndpointBudgetSharp
public import Mathlib.Data.Finset.Max

/-! # The real-boundary displacement has a genus-independent bound

The ordered physical gaps have total square-root length at most sqrt G.
Telescoping the actual intervening band expansions gives this bound at
every positive physical boundary point, including both half-gap sides.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem sqrt_right_le_base_add_sqrt_budget {G : ℝ}
    (hG : (∑j : Fin N,(D.right j-D.left j))≤G) (j : Fin N) :
    Real.sqrt (D.right j) ≤ D.finiteSlitBase j+Real.sqrt G := by
  have hl := D.sqrt_left_le_base_add_prefixRootWidth j
  have hp := (D.prefix_root_packing_bound (j.val+1) (by omega)).2.1
  rw [D.prefixRootWidth_succ (by omega)] at hp
  have htotal := (D.prefixPhysicalWidth_le_total (j.val+1) (by omega)).trans hG
  have hroot := Real.sqrt_le_sqrt htotal
  have heq : (⟨j.val,by omega⟩ : Fin N)=j := Fin.ext rfl
  rw [heq] at hp
  linarith

theorem sqrt_real_le_boundary_add_sqrt_budget {G : ℝ}
    (hG : (∑j : Fin N,(D.right j-D.left j))≤G) {x : ℝ} (hx : 0≤x) :
    Real.sqrt x ≤ (D.finiteQuasimomentumBoundary x).re+Real.sqrt G := by
  classical
  by_cases hgap : ∃j : Fin N,x∈Ioo (D.left j) (D.right j)
  · obtain ⟨j,hj⟩ := hgap
    have hb := D.sqrt_right_le_base_add_sqrt_budget hG j
    have hm := Real.sqrt_le_sqrt hj.2.le
    have he := (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hj)).1
    linarith
  · have hnot (j : Fin N) : x∉Ioo (D.left j) (D.right j) := fun hj => hgap ⟨j,hj⟩
    by_cases hprevious : ∃j : Fin N,D.right j≤x
    · let S : Finset (Fin N) := Finset.univ.filter (fun j => D.right j≤x)
      have hSne : S.Nonempty := by
        obtain ⟨j,hj⟩ := hprevious
        exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun j : Fin N => j.val) hSne
      have hjx : D.right j≤x := (Finset.mem_filter.mp hj).2
      have hband (t : ℝ) (ht : t∈Icc (D.right j) x) (k : Fin N) :
          t∉Ioo (D.left k) (D.right k) := by
        by_cases hkj : k≤j
        · have hb : D.right k≤D.right j := by
            rcases lt_or_eq_of_le hkj with hk | hk
            · exact ((D.separated k j hk).trans (D.width_pos j)).le
            · simp only [hk,le_refl]
          intro hg
          linarith [ht.1,hg.2]
        · have hjk : j<k := lt_of_not_ge hkj
          have hright : x<D.right k := by
            by_contra hn
            have hkS : k∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hn⟩
            have h := hmax k hkS
            exact (show j.val<k.val from hjk).not_ge h
          have hleft : x≤D.left k := by
            by_contra hn
            exact hnot k ⟨lt_of_not_ge hn,hright⟩
          intro hg
          linarith [ht.2,hg.1]
      have he := D.sqrt_band_expansion ((D.left_pos j).trans (D.width_pos j)).le hjx hband
      rw [D.finiteBoundary_right,Complex.ofReal_re] at he
      linarith [D.sqrt_right_le_base_add_sqrt_budget hG j]
    · have hband (t : ℝ) (ht : t∈Icc 0 x) (k : Fin N) :
          t∉Ioo (D.left k) (D.right k) := by
        have hright : x<D.right k := lt_of_not_ge (fun hk => hprevious ⟨k,hk⟩)
        have hleft : x≤D.left k := by
          by_contra hn
          exact hnot k ⟨lt_of_not_ge hn,hright⟩
        intro hg
        linarith [ht.2,hg.1]
      have he := D.sqrt_band_expansion (a:=0) le_rfl hx hband
      simp only [D.finiteQuasimomentumBoundary_zero,Complex.zero_re,Real.sqrt_zero,sub_zero] at he
      linarith [Real.sqrt_nonneg G]

theorem finitePickLift_real_displacement_lower {G : ℝ}
    (hG : (∑j : Fin N,(D.right j-D.left j))≤G) {t : ℝ} (ht : 0≤t) :
    t-Real.sqrt G ≤ (D.finitePickLift (t:ℂ)).re := by
  have h := D.sqrt_real_le_boundary_add_sqrt_budget hG (x:=t^2) (sq_nonneg t)
  rw [Real.sqrt_sq ht] at h
  rw [D.finitePickLift_of_re_nonneg (by simpa using ht),←Complex.ofReal_pow,
    D.finiteQuasimomentumExtension_ofReal]
  linarith

#print axioms sqrt_right_le_base_add_sqrt_budget
#print axioms sqrt_real_le_boundary_add_sqrt_budget
#print axioms finitePickLift_real_displacement_lower

end Cantor.InverseSpectral.Realization.FiniteGapData
