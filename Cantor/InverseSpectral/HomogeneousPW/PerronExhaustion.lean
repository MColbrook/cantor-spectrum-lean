module

public import Cantor.InverseSpectral.HomogeneousPW.PerronDomainMonotone
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicExhaustion

/-! # Actual harmonic allocations on the unbounded finite Denjoy domain

The exhaustion functions are clipped to zero outside their actual open
domains. Monotonicity is proved using genuine Perron competitors. Their
bounded pointwise supremum is harmonic by the canonical Harnack theorem
on small balls, and has the same finite overlap budget.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def clippedDenjoyPerron (R : ℝ) (A : Set ℝ) (n : ℕ) (z : ℂ) : ℝ := by
  classical
  exact if z∈D.boundedDenjoyDomain (R+n) then D.boundedDenjoyPerron (R+n) A z else 0

def exhaustedDenjoyPerron (R : ℝ) (A : Set ℝ) (z : ℂ) : ℝ :=
  ⨆n,D.clippedDenjoyPerron R A n z

theorem clippedDenjoyPerron_nonneg (R : ℝ) (A : Set ℝ) (n : ℕ) (z : ℂ) :
    0≤D.clippedDenjoyPerron R A n z := by
  classical
  by_cases hz : z∈D.boundedDenjoyDomain (R+n)
  · simpa only [clippedDenjoyPerron,if_pos hz] using D.boundedDenjoyPerron_nonneg (R+n) A (subset_closure hz)
  · simp only [clippedDenjoyPerron,if_neg hz,le_refl]

theorem clippedDenjoyPerron_le_one (R : ℝ) (A : Set ℝ) (n : ℕ) (z : ℂ) :
    D.clippedDenjoyPerron R A n z≤1 := by
  classical
  by_cases hz : z∈D.boundedDenjoyDomain (R+n)
  · simpa only [clippedDenjoyPerron,if_pos hz] using D.boundedDenjoyPerron_le_one (R+n) A (subset_closure hz)
  · simp only [clippedDenjoyPerron,if_neg hz,zero_le_one]

theorem clippedDenjoyPerron_mono {R : ℝ} (hR : 0<R) {A : Set ℝ}
    (hAin : realBoundarySet A⊆ball (0:ℂ) R) (z : ℂ) :
    Monotone (fun n=>D.clippedDenjoyPerron R A n z) := by
  classical
  intro m n hmn
  by_cases hm : z∈D.boundedDenjoyDomain (R+m)
  · have hmnR : R+(m:ℝ)≤R+n := by have h : (m:ℝ)≤n := Nat.cast_le.mpr hmn; linarith
    have hn : z∈D.boundedDenjoyDomain (R+n) := ⟨ball_subset_ball hmnR hm.1,hm.2⟩
    simp only [clippedDenjoyPerron,if_pos hm,if_pos hn]
    exact D.boundedDenjoyPerron_mono_radius (by positivity) hmnR
      (hAin.trans (ball_subset_ball (le_add_of_nonneg_right (Nat.cast_nonneg m)))) hm
  · simp only [clippedDenjoyPerron,if_neg hm]
    exact D.clippedDenjoyPerron_nonneg R A n z

theorem exhaustedDenjoyPerron_nonneg (R : ℝ) (A : Set ℝ) (z : ℂ) :
    0≤D.exhaustedDenjoyPerron R A z := by
  change 0≤⨆n,D.clippedDenjoyPerron R A n z
  have hb : BddAbove (range (fun n=>D.clippedDenjoyPerron R A n z)) :=
    ⟨1,by rintro y ⟨n,rfl⟩; exact D.clippedDenjoyPerron_le_one R A n z⟩
  exact (D.clippedDenjoyPerron_nonneg R A 0 z).trans
    (le_ciSup hb 0)

theorem exhaustedDenjoyPerron_le_one (R : ℝ) (A : Set ℝ) (z : ℂ) :
    D.exhaustedDenjoyPerron R A z≤1 :=
  ciSup_le (fun n=>D.clippedDenjoyPerron_le_one R A n z)

theorem exhaustedDenjoyPerron_harmonic {R : ℝ} (hR : 0<R) {A : Set ℝ}
    (hAin : realBoundarySet A⊆ball (0:ℂ) R) :
    HarmonicOnNhd (D.exhaustedDenjoyPerron R A) D.complexFiniteBandsᶜ := by
  classical
  apply harmonicOnNhd_ciSup_of_monotone_exhaustion
    (fun z _=>D.clippedDenjoyPerron_mono hR hAin z)
    (fun z _=>⟨1,by rintro y ⟨n,rfl⟩; exact D.clippedDenjoyPerron_le_one R A n z⟩)
  intro x hx
  obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.mp D.isClosed_complexFiniteBands.isOpen_compl x hx
  obtain ⟨n₀,hn₀⟩:=exists_nat_gt (‖x‖+r-R)
  refine ⟨r,hr,hsub,n₀,?_⟩
  intro n
  have hinc : ball x r⊆D.boundedDenjoyDomain (R+(n+n₀:ℕ)) := by
    intro y hy
    refine ⟨?_,hsub hy⟩
    rw [mem_ball_zero_iff]
    have hnorm : ‖y‖≤dist y x+‖x‖ := by
      simpa only [sub_add_cancel,dist_eq_norm] using norm_add_le (y-x) x
    have hnn : (n₀:ℝ)≤(n+n₀:ℕ) := by exact_mod_cast Nat.le_add_left n₀ n
    linarith [mem_ball.mp hy]
  intro y hy
  have heq : D.clippedDenjoyPerron R A (n+n₀)=ᶠ[𝓝 y]D.boundedDenjoyPerron (R+(n+n₀:ℕ)) A := by
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw
    simp only [clippedDenjoyPerron,if_pos (hinc hw)]
  exact (harmonicAt_congr_nhds heq).2 (D.boundedDenjoyPerron_harmonic _ A y (hinc hy))

theorem tendsto_clippedDenjoyPerron {R : ℝ} (hR : 0<R) {A : Set ℝ}
    (hAin : realBoundarySet A⊆ball (0:ℂ) R) (z : ℂ) :
    Tendsto (fun n=>D.clippedDenjoyPerron R A n z) atTop (𝓝 (D.exhaustedDenjoyPerron R A z)) :=
  tendsto_atTop_ciSup (D.clippedDenjoyPerron_mono hR hAin z)
    ⟨1,by rintro y ⟨n,rfl⟩; exact D.clippedDenjoyPerron_le_one R A n z⟩

theorem exhaustedDenjoyPerron_sum_le {J : Type*} [Fintype J] {R : ℝ} (hR : 0<R)
    (A : J→Set ℝ) (hAin : ∀j,realBoundarySet (A j)⊆ball (0:ℂ) R)
    {L : ℝ} (hL : 0≤L) (hoverlap : ∀x:ℝ,(∑j,(A j).indicator (fun _=>(1:ℝ)) x)≤L) (z : ℂ) :
    (∑j,D.exhaustedDenjoyPerron R (A j) z)≤L := by
  classical
  have ht : Tendsto (fun n=>∑j,D.clippedDenjoyPerron R (A j) n z) atTop
      (𝓝 (∑j,D.exhaustedDenjoyPerron R (A j) z)) :=
    tendsto_finsetSum _ (fun j _=>D.tendsto_clippedDenjoyPerron hR (hAin j) z)
  apply le_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro n
  by_cases hz : z∈D.boundedDenjoyDomain (R+n)
  · simpa only [clippedDenjoyPerron,if_pos hz] using
      D.boundedDenjoyPerron_sum_le (R+n) A hL hoverlap (subset_closure hz)
  · simpa only [clippedDenjoyPerron,if_neg hz,Finset.sum_const_zero] using hL

#print axioms clippedDenjoyPerron_mono
#print axioms exhaustedDenjoyPerron_harmonic
#print axioms tendsto_clippedDenjoyPerron
#print axioms exhaustedDenjoyPerron_sum_le

end Cantor.InverseSpectral.Realization.FiniteGapData
