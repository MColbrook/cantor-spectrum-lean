module

public import Cantor.InverseSpectral.InfiniteAbel.CompactLogContinuity

/-! # The genuine log-data correction is harmonic with exact carrier trace

The actual Green logarithmic pole is removed using its proved finite
limit. The added compactification point lies on the carrier and has its
actual continuous logarithmic datum. No harmonic or boundary identity
is supplied as an input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem harmonicOnNhd_compactLogRaw {x : ℝ} (hx : x<0) :
    HarmonicOnNhd (compactLogRaw D x) ((realCarrier (compactSpectrum E))ᶜ \ {(x : ℂ)}) := by
  have hpneg : compactLogPole x<0 := (compactLogPole_lt_negative_one hx).trans (by norm_num)
  have hpΩ : (compactLogPole x : ℂ)∈(realCarrier E)ᶜ := fun h=>not_lt_of_ge (hmin.2 h.2) hpneg
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hGp := harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0 hpΩ
  have hg := harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden
  have hlog := harmonicOnNhd_log_norm_sub_of_finrank_eq_two (by simp) (x : ℂ)
  intro w hw
  have hw0 : w≠0 := by
    intro heq
    apply hw.1
    rw [heq]
    exact ⟨by simp,Or.inl rfl⟩
  have hqΩ : kelvinCoordinate w∈(realCarrier E)ᶜ :=
    fun h=>hw.1 ((mem_compactCarrier_iff_kelvinCoordinate hw0).mpr h)
  have hpEq : (compactLogPole x : ℂ)=kelvinCoordinate (x : ℂ) := by
    simp only [compactLogPole,kelvinCoordinate,ofReal_sub,ofReal_inv,ofReal_one]
  have hq : kelvinCoordinate w≠(compactLogPole x : ℂ) := by
    intro heq
    apply hw.2
    change w=(x : ℂ)
    rw [hpEq] at heq
    exact kelvinCoordinate_injective heq
  have hComp := harmonicAt_comp_analyticAt (hGp _ ⟨hqΩ,hq⟩)
    ((analyticAt_id.inv hw0).sub analyticAt_const)
  exact ((hlog w hw.2).add hComp).sub (hg w hw.1)

theorem harmonicOnNhd_compactLogDirichlet {x : ℝ} (hx : x<0) :
    HarmonicOnNhd (compactLogDirichlet D x) (realCarrier (compactSpectrum E))ᶜ := by
  have hxc : (x : ℂ)≠0 := by exact_mod_cast hx.ne
  have hxΩ : (x : ℂ)∈(realCarrier (compactSpectrum E))ᶜ := by
    intro h
    have h0 := (compactSpectrum_subset_unit_interval hmin h.2).1
    simpa only [ofReal_re] using not_lt_of_ge h0 hx
  have hΩ : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  let F : ℂ → ℝ := Function.update (compactLogRaw D x) 0 (Real.log ‖(x : ℂ)‖)
  have hF : HarmonicOnNhd F ((realCarrier (compactSpectrum E))ᶜ \ {(x : ℂ)}) := by
    intro w hw
    have hw0 : w≠0 := by
      intro heq
      apply hw.1
      rw [heq]
      exact ⟨by simp,Or.inl rfl⟩
    have heq : F=ᶠ[𝓝 w] compactLogRaw D x := (eventually_ne_nhds hw0).mono
      (fun z hz=>Function.update_of_ne hz _ _)
    exact (harmonicAt_congr_nhds heq).mpr
      (harmonicOnNhd_compactLogRaw enum D labels ha hb hE hmin hU hk hk1 hden hx w hw)
  have hlim : Tendsto F (𝓝[≠] (x : ℂ)) (𝓝 (compactLogPoleValue D x)) := by
    apply (tendsto_compactLogRaw_at_pole enum D labels ha hb hE hmin hU hk hk1 hden hx).congr'
    filter_upwards [(eventually_ne_nhds hxc).filter_mono nhdsWithin_le_nhds] with z hz
    exact (Function.update_of_ne hz _ _).symm
  exact harmonicOnNhd_update_of_tendsto (by simp) (hΩ.mem_nhds hxΩ) hF hlim

theorem compactLogDirichlet_trace {x : ℝ} (hx : x<0) {w : ℂ}
    (hw : w∈realCarrier (compactSpectrum E)) :
    compactLogDirichlet D x w=Real.log ‖w-(x : ℂ)‖ := by
  by_cases hw0 : w=0
  · rw [hw0,compactLogDirichlet_zero D hx.ne,zero_sub,norm_neg]
  have hwx : w≠(x : ℂ) := by
    intro heq
    rw [heq] at hw
    have h0 := (compactSpectrum_subset_unit_interval hmin hw.2).1
    exact not_lt_of_ge (by simpa only [ofReal_re] using h0) hx
  have hq := (mem_compactCarrier_iff_kelvinCoordinate hw0).mp hw
  rw [compactLogDirichlet_of_ne D x hw0 hwx,compactLogRaw,
    originalDenjoyGreen_zero_on_original enum D labels ha hb hmin (compactLogPole x) hq,
    originalKelvinGreen_zero_on_carrier enum D labels ha hb hmin hw,add_zero,sub_zero]

#print axioms harmonicOnNhd_compactLogRaw
#print axioms harmonicOnNhd_compactLogDirichlet
#print axioms compactLogDirichlet_trace

end Cantor.InverseSpectral.InfiniteAbel
