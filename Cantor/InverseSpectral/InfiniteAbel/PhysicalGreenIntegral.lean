module

public import Cantor.InverseSpectral.InfiniteAbel.PhysicalGreenConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Actual compact-forcing Green integral convergence

Forcing vanishes near the pole and has genuine compact support. The
original Green kernel is continuous on that support, so it supplies an
actual finite constant dominating every admitted bounded-radius kernel.
Measurability and pointwise convergence are proved, and canonical
Lebesgue dominated convergence gives the true integral limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem continuousOn_perronGreen_mul_forcing {Omega : Opens ℂ} (hb : IsBounded (Omega : Set ℂ))
    {p : ℂ} (hp : p ∈ Omega) {F : ℂ → ℝ} (hF : Continuous F) (hFp : p ∉ tsupport F) :
    ContinuousOn (fun z => perronGreen Omega p z*F z) Omega := by
  intro z hz
  by_cases hzp : z=p
  · subst z
    have hzero : F =ᶠ[𝓝 p] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hFp
    have heq : (fun z => perronGreen Omega p z*F z) =ᶠ[𝓝 p] (fun _ => 0) :=
      hzero.mono (fun z hz => by change perronGreen Omega p z*F z=0; rw [hz,mul_zero])
    exact ((continuousAt_congr heq).mpr continuousAt_const).continuousWithinAt
  · exact (((harmonicOnNhd_perronGreen Omega.isOpen hb hp z ⟨hz,hzp⟩).1.continuousAt).mul
      hF.continuousAt).continuousWithinAt

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem tendsto_physicalGreen_integral {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ)
    {F : ℂ → ℝ} (hF : Continuous F) (hFs : HasCompactSupport F) (hFp : (p : ℂ) ∉ tsupport F) :
    Tendsto (fun n => ∫ z in physicalCutoffDomain E hE n,
      perronGreen (physicalCutoffDomain E hE n) (p : ℂ) z*F z) atTop
      (𝓝 (∫ z, originalDenjoyGreen D p z*F z)) := by
  let fn : ℕ → ℂ → ℝ := fun n => (physicalCutoffDomain E hE n : Set ℂ).indicator
    (fun z => perronGreen (physicalCutoffDomain E hE n) (p : ℂ) z*F z)
  have hK : IsCompact (tsupport F) := hFs.isCompact
  have hGc : ContinuousOn (originalDenjoyGreen D p) (tsupport F) := by
    intro z hz
    have hzp : z ≠ (p : ℂ) := by intro heq; exact hFp (heq ▸ hz)
    exact (continuousAt_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden hp hzp).continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hGc.abs).bddAbove
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hGB (z : ℂ) (hz : z ∈ tsupport F) : |originalDenjoyGreen D p z| ≤ B :=
    (hC (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hinside : ∀ᶠ n in atTop, (p : ℂ) ∈ physicalCutoffDomain E hE n := by
    filter_upwards [tendsto_physicalCutoffRadius.eventually_gt_atTop ‖(p : ℂ)‖] with n hn
    exact ⟨by simpa only [mem_ball,dist_zero_right] using hn,hp⟩
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fn n) volume := by
    filter_upwards [hinside] with n hn
    apply (aestronglyMeasurable_indicator_iff (physicalCutoffDomain E hE n).isOpen.measurableSet).mpr
    exact (continuousOn_perronGreen_mul_forcing (isBounded_ball.subset sdiff_subset) hn hF hFp).aestronglyMeasurable
      (physicalCutoffDomain E hE n).isOpen.measurableSet
  have hbound : ∀ᶠ n in atTop, ∀ᵐ z ∂volume, ‖fn n z‖ ≤ B*|F z| := by
    filter_upwards [hinside] with n hn
    apply Eventually.of_forall
    intro z
    by_cases hzK : z ∈ tsupport F
    · have hzp : z ≠ (p : ℂ) := by intro heq; exact hFp (heq ▸ hzK)
      by_cases hz : z ∈ physicalCutoffDomain E hE n
      · have hg0 := perronGreen_nonneg (physicalCutoffDomain E hE n).isOpen (isBounded_ball.subset sdiff_subset) hn hz hzp
        have hgle := boundedGreen_le_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden
          (Omega := physicalCutoffDomain E hE n) (isBounded_ball.subset sdiff_subset)
          (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 _)
          (fun _ hw => hw.2) hn hz hzp
        have hgB : perronGreen (physicalCutoffDomain E hE n) (p : ℂ) z ≤ B :=
          hgle.trans ((le_abs_self _).trans (hGB z hzK))
        simp only [fn, indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
        exact mul_le_mul_of_nonneg_right hgB (abs_nonneg _)
      · simp only [fn, indicator_of_notMem hz, norm_zero]
        exact mul_nonneg hB (abs_nonneg _)
    · have hzero : F z=0 := image_eq_zero_of_notMem_tsupport hzK
      simp [fn,hzero]
  have hint : Integrable (fun z => B*|F z|) volume :=
    (hF.abs.integrable_of_hasCompactSupport hFs.abs).const_mul B
  have hlim : ∀ z : ℂ, Tendsto (fun n => fn n z) atTop (𝓝 (originalDenjoyGreen D p z*F z)) := by
    intro z
    by_cases hzp : z=(p : ℂ)
    · subst z
      have hzero : F (p : ℂ)=0 := image_eq_zero_of_notMem_tsupport hFp
      have hfn0 (n : ℕ) : fn n (p : ℂ)=0 := by
        by_cases hpN : (p : ℂ) ∈ physicalCutoffDomain E hE n
        · dsimp only [fn]
          rw [indicator_of_mem hpN]
          change perronGreen (physicalCutoffDomain E hE n) (p : ℂ) (p : ℂ)*F (p : ℂ)=0
          rw [hzero,mul_zero]
        · exact indicator_of_notMem hpN _
      rw [hzero,mul_zero]
      have heq : (fun n => fn n (p : ℂ))=(fun _ : ℕ => 0) := funext hfn0
      rw [heq]
      exact tendsto_const_nhds
    by_cases hzE : z ∈ realCarrier E
    · have hzero := originalDenjoyGreen_zero_on_original enum D labels ha hb hmin p hzE
      have hn (n : ℕ) : z ∉ physicalCutoffDomain E hE n := fun h => h.2 hzE
      simpa only [fn,indicator_of_notMem (hn _),hzero,zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have ht := (tendsto_physicalCutoffGreen enum D labels ha hb hE hmin hU hk hk1 hden hp hzE hzp).mul_const (F z)
      apply ht.congr'
      filter_upwards [tendsto_physicalCutoffRadius.eventually_gt_atTop ‖z‖] with n hn
      have hz : z ∈ physicalCutoffDomain E hE n := ⟨by simpa only [mem_ball,dist_zero_right] using hn,hzE⟩
      exact (indicator_of_mem hz (fun w : ℂ => perronGreen (physicalCutoffDomain E hE n) (p : ℂ) w*F w)).symm
  have ht := tendsto_integral_filter_of_dominated_convergence (fun z => B*|F z|) hmeas hbound hint (Eventually.of_forall hlim)
  convert! ht using 1
  funext n
  exact (integral_indicator (physicalCutoffDomain E hE n).isOpen.measurableSet).symm

#print axioms continuousOn_perronGreen_mul_forcing
#print axioms tendsto_physicalGreen_integral

end Cantor.InverseSpectral.InfiniteAbel
