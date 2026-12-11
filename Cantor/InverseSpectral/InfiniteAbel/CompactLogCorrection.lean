module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalNegativePoleTail
public import Cantor.InverseSpectral.InfiniteAbel.KelvinLogIdentities
public import Cantor.InverseSpectral.InfiniteAbel.OriginalRegularContinuity

/-! # Actual logarithmic Dirichlet correction and its removable values

For a real compact pole x<0, Kelvin inversion gives the original pole
x^-1-1. Actual Green logarithmic cancellation supplies its finite value
at x; actual all-negative-pole decay supplies its value at zero. These
are proved limits of the actual kernels, not prescribed regularity data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

def compactLogRaw (D : ∀n,FiniteGapData n) (x : ℝ) (w : ℂ) : ℝ :=
  Real.log ‖w-(x : ℂ)‖+originalDenjoyGreen D (compactLogPole x) (kelvinCoordinate w)-originalKelvinGreen D w

def compactLogPoleValue (D : ∀n,FiniteGapData n) (x : ℝ) : ℝ :=
  originalGreenRegularPart D (compactLogPole x) (compactLogPole x : ℂ)+
    2*Real.log ‖(x : ℂ)‖-originalKelvinGreen D (x : ℂ)

def compactLogDirichlet (D : ∀n,FiniteGapData n) (x : ℝ) : ℂ → ℝ :=
  Function.update (Function.update (compactLogRaw D x) 0 (Real.log ‖(x : ℂ)‖))
    (x : ℂ) (compactLogPoleValue D x)

theorem compactLogRaw_eq_regular (D : ∀n,FiniteGapData n) {x : ℝ} (hx : x≠0)
    {w : ℂ} (hw : w≠0) (hwx : w≠(x : ℂ)) :
    compactLogRaw D x w=originalGreenRegularPart D (compactLogPole x) (kelvinCoordinate w)+
      Real.log ‖w‖+Real.log ‖(x : ℂ)‖-originalKelvinGreen D w := by
  have hxc : (x : ℂ)≠0 := by exact_mod_cast hx
  have hpEq : (compactLogPole x : ℂ)=kelvinCoordinate (x : ℂ) := by
    simp only [compactLogPole,kelvinCoordinate,ofReal_sub,ofReal_inv,ofReal_one]
  have hq : kelvinCoordinate w≠(compactLogPole x : ℂ) := by
    intro heq
    rw [hpEq] at heq
    exact hwx (kelvinCoordinate_injective heq)
  have hlog := log_norm_kelvin_sub hw hxc hwx
  rw [← hpEq] at hlog
  rw [originalGreenRegularPart_of_ne D (compactLogPole x) hq]
  dsimp only [compactLogRaw]
  linarith

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem tendsto_compactLogRaw_at_pole {x : ℝ} (hx : x<0) :
    Tendsto (compactLogRaw D x) (𝓝[≠] (x : ℂ)) (𝓝 (compactLogPoleValue D x)) := by
  have hxc : (x : ℂ)≠0 := by exact_mod_cast hx.ne
  have hpneg : compactLogPole x<0 := (compactLogPole_lt_negative_one hx).trans (by norm_num)
  have hpΩ : (compactLogPole x : ℂ)∈(realCarrier E)ᶜ := fun h=>not_lt_of_ge (hmin.2 h.2) hpneg
  have hpEq : kelvinCoordinate (x : ℂ)=(compactLogPole x : ℂ) := by
    simp only [compactLogPole,kelvinCoordinate,ofReal_sub,ofReal_inv,ofReal_one]
  have hφ : ContinuousAt kelvinCoordinate (x : ℂ) := (continuousAt_inv₀ hxc).sub_const 1
  have hR := ((continuous_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hk1 hden hpΩ).continuousAt.tendsto.comp hφ.tendsto)
  rw [hpEq] at hR
  have hlog : Tendsto (fun w : ℂ=>Real.log ‖w‖) (𝓝 (x : ℂ)) (𝓝 (Real.log ‖(x : ℂ)‖)) :=
    (continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hxc)).tendsto
  have hg := (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden).continuousAt.tendsto (x := (x : ℂ))
  have ht := (((hR.add hlog).add_const (Real.log ‖(x : ℂ)‖)).sub hg).mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (x : ℂ) ≤ 𝓝 (x : ℂ))
  have hvalue : originalGreenRegularPart D (compactLogPole x) (compactLogPole x : ℂ)+
      Real.log ‖(x : ℂ)‖+Real.log ‖(x : ℂ)‖-originalKelvinGreen D (x : ℂ)=compactLogPoleValue D x := by
    dsimp only [compactLogPoleValue]
    ring
  rw [hvalue] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_ne_nhds hxc).filter_mono nhdsWithin_le_nhds] with w hwx hw
  exact (compactLogRaw_eq_regular D hx.ne hw hwx).symm

theorem tendsto_compactLogRaw_at_zero {x : ℝ} (hx : x<0) :
    Tendsto (compactLogRaw D x) (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log ‖(x : ℂ)‖)) := by
  have hxc : (x : ℂ)≠0 := by exact_mod_cast hx.ne
  have hpneg : compactLogPole x<0 := (compactLogPole_lt_negative_one hx).trans (by norm_num)
  have hGp := (tendsto_originalGreen_negative_pole_cobounded enum D labels ha hb hE hmin hU hk hk1 hden hpneg).comp
    tendsto_kelvinCoordinate_zero_cobounded
  have hlogc : ContinuousAt (fun w : ℂ=>Real.log ‖w-(x : ℂ)‖) (0 : ℂ) :=
    ((continuousAt_id.sub_const (x : ℂ)).norm).log
      (norm_ne_zero_iff.mpr (by simpa only [id_eq,zero_sub] using neg_ne_zero.mpr hxc))
  have hlog := hlogc.tendsto
  have hg := (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden).continuousAt.tendsto (x := (0 : ℂ))
  have ht := ((hlog.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ))).add hGp).sub
    (hg.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ)))
  simp only [Function.comp_def,zero_sub,norm_neg,originalKelvinGreen_zero,add_zero,sub_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun w=>rfl)

#print axioms compactLogRaw_eq_regular
#print axioms tendsto_compactLogRaw_at_pole
#print axioms tendsto_compactLogRaw_at_zero

end Cantor.InverseSpectral.InfiniteAbel
