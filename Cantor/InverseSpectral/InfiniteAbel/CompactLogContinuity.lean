module

public import Cantor.InverseSpectral.InfiniteAbel.CompactLogCorrection

/-! # The actual logarithmic correction is continuous at both removed points -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem compactLogDirichlet_of_ne (D : ∀n,FiniteGapData n) (x : ℝ) {w : ℂ}
    (hw : w≠0) (hwx : w≠(x : ℂ)) : compactLogDirichlet D x w=compactLogRaw D x w := by
  rw [compactLogDirichlet,Function.update_of_ne hwx,Function.update_of_ne hw]

theorem compactLogDirichlet_zero (D : ∀n,FiniteGapData n) {x : ℝ} (hx : x≠0) :
    compactLogDirichlet D x 0=Real.log ‖(x : ℂ)‖ := by
  have hxc : (x : ℂ)≠0 := by exact_mod_cast hx
  rw [compactLogDirichlet,Function.update_of_ne hxc.symm]
  simp

theorem compactLogDirichlet_at_pole (D : ∀n,FiniteGapData n) (x : ℝ) :
    compactLogDirichlet D x (x : ℂ)=compactLogPoleValue D x := by
  simp [compactLogDirichlet]

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem continuousAt_compactLogRaw {x : ℝ} (hx : x<0) {w : ℂ}
    (hw : w≠0) (hwx : w≠(x : ℂ)) : ContinuousAt (compactLogRaw D x) w := by
  have hpneg : compactLogPole x<0 := (compactLogPole_lt_negative_one hx).trans (by norm_num)
  have hpΩ : (compactLogPole x : ℂ)∈(realCarrier E)ᶜ := fun h=>not_lt_of_ge (hmin.2 h.2) hpneg
  have hpEq : (compactLogPole x : ℂ)=kelvinCoordinate (x : ℂ) := by
    simp only [compactLogPole,kelvinCoordinate,ofReal_sub,ofReal_inv,ofReal_one]
  have hq : kelvinCoordinate w≠(compactLogPole x : ℂ) := by
    intro heq
    rw [hpEq] at heq
    exact hwx (kelvinCoordinate_injective heq)
  have hGp := (continuousAt_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden hpΩ hq).comp
    ((continuousAt_inv₀ hw).sub_const 1)
  have hlog := (continuousAt_id.sub_const (x : ℂ)).norm.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwx))
  exact (hlog.add hGp).sub (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden).continuousAt

theorem continuous_compactLogDirichlet {x : ℝ} (hx : x<0) : Continuous (compactLogDirichlet D x) := by
  have hxc : (x : ℂ)≠0 := by exact_mod_cast hx.ne
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hwx : w=(x : ℂ)
  · subst w
    apply continuousAt_update_same.mpr
    have ht := tendsto_compactLogRaw_at_pole enum D labels ha hb hE hmin hU hk hk1 hden hx
    apply ht.congr'
    filter_upwards [(eventually_ne_nhds hxc).filter_mono nhdsWithin_le_nhds] with z hz
    exact (Function.update_of_ne hz _ _).symm
  · apply (continuousAt_update_of_ne hwx).mpr
    by_cases hw : w=0
    · subst w
      exact continuousAt_update_same.mpr
        (tendsto_compactLogRaw_at_zero enum D labels ha hb hE hmin hU hk hk1 hden hx)
    · apply (continuousAt_update_of_ne hw).mpr
      exact continuousAt_compactLogRaw enum D labels ha hb hE hmin hU hk hk1 hden hx hw hwx

#print axioms compactLogDirichlet_of_ne
#print axioms compactLogDirichlet_zero
#print axioms compactLogDirichlet_at_pole
#print axioms continuousAt_compactLogRaw
#print axioms continuous_compactLogDirichlet

end Cantor.InverseSpectral.InfiniteAbel
