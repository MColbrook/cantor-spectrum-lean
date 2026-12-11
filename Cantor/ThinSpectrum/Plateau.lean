module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Explicit continuous plateau weights for periodic concatenation -/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set

def plateau (a b d x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x-a+d)/d) ((b+d-x)/d)))

theorem continuous_plateau (a b d : ℝ) : Continuous (plateau a b d) := by
  unfold plateau
  fun_prop

theorem plateau_nonneg (a b d x : ℝ) : 0 ≤ plateau a b d x := le_max_left _ _

theorem plateau_le_one (a b d x : ℝ) : plateau a b d x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem plateau_eq_one {a b d x : ℝ} (hd : 0 < d) (hx : x∈Icc a b) :
    plateau a b d x=1 := by
  have h1 : 1 ≤ (x-a+d)/d := (le_div_iff₀ hd).mpr (by linarith [hx.1])
  have h2 : 1 ≤ (b+d-x)/d := (le_div_iff₀ hd).mpr (by linarith [hx.2])
  change max 0 (min 1 (min ((x-a+d)/d) ((b+d-x)/d)))=1
  rw [min_eq_left (le_min h1 h2),max_eq_right (by norm_num : (0:ℝ)≤1)]

theorem plateau_eq_zero_of_left {a b d x : ℝ} (hd : 0 < d) (hx : x≤a-d) :
    plateau a b d x=0 := by
  have h1 : (x-a+d)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  exact max_eq_left ((min_le_right 1 _).trans ((min_le_left _ _).trans h1))

theorem plateau_eq_zero_of_right {a b d x : ℝ} (hd : 0 < d) (hx : b+d≤x) :
    plateau a b d x=0 := by
  have h2 : (b+d-x)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  exact max_eq_left ((min_le_right 1 _).trans ((min_le_right _ _).trans h2))

theorem mem_Ioo_of_plateau_ne_zero {a b d x : ℝ} (hd : 0 < d)
    (hx : plateau a b d x≠0) : x∈Ioo (a-d) (b+d) := by
  constructor
  · by_contra h
    exact hx (plateau_eq_zero_of_left hd (le_of_not_gt h))
  · by_contra h
    exact hx (plateau_eq_zero_of_right hd (le_of_not_gt h))

theorem plateau_eq_zero_of_disjoint {a b a' b' d x : ℝ} (hd : 0 < d)
    (hdisj : Disjoint (Ioo (a-d) (b+d)) (Ioo (a'-d) (b'+d)))
    (hx : plateau a b d x≠0) : plateau a' b' d x=0 := by
  by_contra h'
  exact Set.disjoint_left.mp hdisj (mem_Ioo_of_plateau_ne_zero hd hx)
    (mem_Ioo_of_plateau_ne_zero hd h')

#print axioms plateau_eq_one
#print axioms mem_Ioo_of_plateau_ne_zero
#print axioms plateau_eq_zero_of_disjoint

end Cantor.ThinSpectrum
