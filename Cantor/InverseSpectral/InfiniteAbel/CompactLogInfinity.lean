module

public import Cantor.InverseSpectral.InfiniteAbel.CompactLogHarmonic

/-! # Exact infinity value and boundedness of the actual log-data solution

The Green reciprocity theorem identifies its infinity value with the
compact Green potential minus the exact Robin constant. Continuity and
that actual finite limit prove global boundedness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_abs_bound_of_continuous_cobounded_limit {H : ℂ → ℝ} (hc : Continuous H)
    {L : ℝ} (ht : Tendsto H (cobounded ℂ) (𝓝 L)) : ∃M : ℝ,∀z,|H z|≤M := by
  have hevent : ∀ᶠ z in cobounded ℂ,|H z-L|<1 := by
    have h := (Metric.tendsto_nhds.mp ht) 1 zero_lt_one
    simpa only [Real.dist_eq] using h
  rw [Metric.cobounded_eq_cocompact] at hevent
  obtain ⟨K,hK,houtside⟩ := mem_cocompact.mp hevent
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M (|L|+1),?_⟩
  intro z
  by_cases hz : z∈K
  · have hzbound : |H z|≤M := by simpa only [Real.norm_eq_abs] using hM z hz
    exact hzbound.trans (le_max_left _ _)
  · have hsmall : |H z-L|<1 := houtside hz
    have htri := abs_add_le (H z-L) L
    rw [sub_add_cancel] at htri
    exact (by linarith : |H z|≤|L|+1).trans (le_max_right _ _)

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem tendsto_compactLogRaw_cobounded {x : ℝ} (hx : x<0) :
    Tendsto (compactLogRaw D x) (cobounded ℂ)
      (𝓝 (originalKelvinGreen D (x : ℂ)-originalGreenRegularPart D (-1) (-1))) := by
  have hpneg : compactLogPole x<0 := (compactLogPole_lt_negative_one hx).trans (by norm_num)
  have hpΩ : (compactLogPole x : ℂ)∈(realCarrier E)ᶜ := fun h=>not_lt_of_ge (hmin.2 h.2) hpneg
  have hmΩ : ((-1 : ℝ) : ℂ)∈(realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  have hmp : (-1 : ℂ)≠(compactLogPole x : ℂ) := by
    intro heq
    have hRe := congrArg Complex.re heq
    simp only [neg_re,one_re,ofReal_re] at hRe
    linarith [compactLogPole_lt_negative_one hx]
  have hGp := (continuousAt_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden hpΩ hmp).tendsto.comp
    tendsto_kelvinCoordinate_cobounded
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hvalue : originalDenjoyGreen D (compactLogPole x) (-1)=originalKelvinGreen D (x : ℂ) := by
    have hs := originalDenjoyGreen_symm enum D labels ha hb hE hmin hU hk hden0 hpΩ hmΩ
    simpa only [originalKelvinGreen,compactLogPole,kelvinCoordinate,ofReal_sub,ofReal_inv,ofReal_one,ofReal_neg] using! hs
  have hlog := tendsto_log_norm_sub_log_norm_cobounded (x : ℂ)
  have hg := originalKelvinGreen_logarithmic_normalization enum D labels ha hb hE hmin hU hk hk1 hden
  have ht := (hlog.sub hg).add hGp
  rw [hvalue] at ht
  simp only [Complex.ofReal_neg,Complex.ofReal_one] at ht
  have hnormvalue : (0-originalGreenRegularPart D (-1) (-1))+originalKelvinGreen D (x : ℂ)=
      originalKelvinGreen D (x : ℂ)-originalGreenRegularPart D (-1) (-1) := by ring
  rw [hnormvalue] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun w=>by dsimp only [compactLogRaw,Function.comp_def];ring)

theorem tendsto_compactLogDirichlet_cobounded {x : ℝ} (hx : x<0) :
    Tendsto (compactLogDirichlet D x) (cobounded ℂ)
      (𝓝 (originalKelvinGreen D (x : ℂ)-originalGreenRegularPart D (-1) (-1))) := by
  apply (tendsto_compactLogRaw_cobounded enum D labels ha hb hE hmin hU hk hk1 hden hx).congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max 0 ‖(x : ℂ)‖)] with w hw
  have hw0 : w≠0 := norm_pos_iff.mp ((le_max_left _ _).trans_lt hw)
  have hwx : w≠(x : ℂ) := by intro heq;rw [heq] at hw;exact not_lt_of_ge (le_max_right _ _) hw
  exact (compactLogDirichlet_of_ne D x hw0 hwx).symm

theorem exists_bound_compactLogDirichlet {x : ℝ} (hx : x<0) :
    ∃M : ℝ,∀z,|compactLogDirichlet D x z|≤M :=
  exists_abs_bound_of_continuous_cobounded_limit
    (continuous_compactLogDirichlet enum D labels ha hb hE hmin hU hk hk1 hden hx)
    (tendsto_compactLogDirichlet_cobounded enum D labels ha hb hE hmin hU hk hk1 hden hx)

#print axioms exists_abs_bound_of_continuous_cobounded_limit
#print axioms tendsto_compactLogRaw_cobounded
#print axioms tendsto_compactLogDirichlet_cobounded
#print axioms exists_bound_compactLogDirichlet

end Cantor.InverseSpectral.InfiniteAbel
