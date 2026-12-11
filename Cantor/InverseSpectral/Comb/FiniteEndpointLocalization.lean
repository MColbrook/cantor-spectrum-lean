module

public import Cantor.InverseSpectral.Comb.FiniteGapBudget
public import Cantor.InverseSpectral.Realization.Boundary.ClosedPickExtension
public import Cantor.InverseSpectral.Realization.Boundary.PickVerticalMonotonicity
import all Mathlib.Basic.Complex.Basic

/-! # Actual square-root band expansion for finite physical endpoints

The genuine finite Pick lift is continuous on the closed half-plane.
Its coefficient-one imaginary expansion implies real-band expansion.
Pulling the real endpoints back by the actual square root therefore
gives quantitative inequalities between physical energies and slit
bases. No prevertex localization is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem continuousOn_finitePickLift_closed :
    ContinuousOn D.finitePickLift {z : ℂ | 0 ≤ z.im} := by
  change ContinuousOn (closedPickExtension D.finiteQuasimomentumExtension) {z : ℂ | 0 ≤ z.im}
  apply continuousOn_closedPickExtension D.continuousOn_finiteQuasimomentumExtension
  intro x hx
  rw [D.finiteQuasimomentumExtension_ofReal]
  obtain ⟨r,_,hr⟩ := D.finiteBoundary_negative_value hx
  rw [hr]
  simp

theorem finitePickLift_sqrt_real {x : ℝ} (hx : 0 ≤ x) :
    D.finitePickLift (Real.sqrt x:ℂ) = D.finiteQuasimomentumBoundary x := by
  rw [D.finitePickLift_of_re_nonneg (by simpa using Real.sqrt_nonneg x)]
  have hs : (Real.sqrt x:ℂ)^2 = (x:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hx]
  rw [hs,D.finiteQuasimomentumExtension_ofReal]

theorem sqrt_band_expansion {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hband : ∀x∈Icc a b,∀j : Fin N,x ∉ Ioo (D.left j) (D.right j)) :
    (D.finiteQuasimomentumBoundary a).re-Real.sqrt a ≤
      (D.finiteQuasimomentumBoundary b).re-Real.sqrt b := by
  have hb : 0 ≤ b := ha.trans hab
  have hroot : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hreal (t : ℝ) (ht : t ∈ Icc (Real.sqrt a) (Real.sqrt b)) :
      (D.finitePickLift (t:ℂ)).im = 0 := by
    have ht0 : 0 ≤ t := (Real.sqrt_nonneg a).trans ht.1
    have ht2 : t^2 ∈ Icc a b := by
      constructor
      · calc
          a = (Real.sqrt a)^2 := (Real.sq_sqrt ha).symm
          _ ≤ t^2 := pow_le_pow_left₀ (Real.sqrt_nonneg a) ht.1 2
      · calc
          t^2 ≤ (Real.sqrt b)^2 := pow_le_pow_left₀ ht0 ht.2 2
          _ = b := Real.sq_sqrt hb
    obtain ⟨r,_,hr⟩ := D.finiteBoundary_band_value (sq_nonneg t) (hband _ ht2)
    rw [D.finitePickLift_of_re_nonneg (by simpa using ht0)]
    have hs : (t:ℂ)^2 = ((t^2:ℝ):ℂ) := by simp
    rw [hs,D.finiteQuasimomentumExtension_ofReal,hr]
    exact Complex.ofReal_im _
  have h := Comb.pick_transition_expands_real_band D.continuousOn_finitePickLift_closed
    D.differentiableOn_finitePickLift (fun _ hz => D.finitePickLift_im_ge hz) hreal hroot
  rw [D.finitePickLift_sqrt_real ha,D.finitePickLift_sqrt_real hb] at h
  exact h

theorem sqrt_initial_band_bound (j : Fin N) (hj : j.val = 0) :
    Real.sqrt (D.left j) ≤ D.finiteSlitBase j := by
  have hband (x : ℝ) (hx : x ∈ Icc 0 (D.left j)) (k : Fin N) :
      x ∉ Ioo (D.left k) (D.right k) := by
    have hleft : D.left j ≤ D.left k := by
      by_cases hkj : k = j
      · simp only [hkj,le_refl]
      · exact ((D.width_pos j).trans (D.separated j k (by
          simp only [Fin.lt_iff_val_lt_val]
          have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          omega))).le
    intro hg
    linarith [hx.2,hg.1]
  have h := D.sqrt_band_expansion (a:=0) (by norm_num) (D.left_pos j).le hband
  simp only [D.finiteQuasimomentumBoundary_zero,Complex.zero_re,Real.sqrt_zero,sub_zero,
    D.finiteBoundary_left,Complex.ofReal_re] at h
  linarith

theorem sqrt_consecutive_band_bound {i j : Fin N} (hij : i.val+1 = j.val) :
    D.finiteSlitBase i-Real.sqrt (D.right i) ≤ D.finiteSlitBase j-Real.sqrt (D.left j) := by
  have hijlt : i < j := by omega
  have hband (x : ℝ) (hx : x ∈ Icc (D.right i) (D.left j)) (k : Fin N) :
      x ∉ Ioo (D.left k) (D.right k) := by
    by_cases hki : k ≤ i
    · have hright : D.right k ≤ D.right i := by
        rcases lt_or_eq_of_le hki with hk | hk
        · exact ((D.separated k i hk).trans (D.width_pos i)).le
        · simp only [hk,le_refl]
      intro hg
      linarith [hx.1,hg.2]
    · have hjk : j ≤ k := by omega
      have hleft : D.left j ≤ D.left k := by
        rcases lt_or_eq_of_le hjk with hk | hk
        · exact ((D.width_pos j).trans (D.separated j k hk)).le
        · simp only [hk,le_refl]
      intro hg
      linarith [hx.2,hg.1]
  have h := D.sqrt_band_expansion ((D.left_pos i).trans (D.width_pos i)).le
    (D.separated i j hijlt).le hband
  simpa only [D.finiteBoundary_right,D.finiteBoundary_left,Complex.ofReal_re] using h

#print axioms continuousOn_finitePickLift_closed
#print axioms finitePickLift_sqrt_real
#print axioms sqrt_band_expansion
#print axioms sqrt_initial_band_bound
#print axioms sqrt_consecutive_band_bound

end Cantor.InverseSpectral.Realization.FiniteGapData
