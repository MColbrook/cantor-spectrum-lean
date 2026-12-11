module

public import Cantor.InverseSpectral.Realization.Boundary.SpectralExhaustion
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicExhaustion

/-! # The actual continuous harmonic Martin limit on the original Denjoy domain

Actual finite Martin monotonicity and the actual physical-budget bound
construct the supremum. The proved exhaustion and canonical Harnack theorem
give genuine harmonicity off the original set. The proved common modulus
gives continuity and zero values on the original set. Every original gap
has a positive value, witnessed by an actual finite critical tip.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators

def infiniteMartin (D : ∀n, FiniteGapData n) (z : ℂ) : ℝ := ⨆n, (D n).finiteMartin z

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right)
  {G : ℝ} (hG : ∀n, (∑j : Fin n, ((D n).right j-(D n).left j))≤G)

include hG in
theorem finiteMartin_range_bddAbove (z : ℂ) : BddAbove (range (fun n => (D n).finiteMartin z)) :=
  ⟨Real.sqrt ‖z‖+1+G/2,by rintro y ⟨n,rfl⟩; exact (D n).finiteMartin_le_uniform (hG n) z⟩

include hG in
theorem finiteMartin_le_infiniteMartin (n : ℕ) (z : ℂ) : (D n).finiteMartin z ≤ infiniteMartin D z :=
  le_ciSup (finiteMartin_range_bddAbove D hG z) n

include hG in
theorem infiniteMartin_nonneg (z : ℂ) : 0 ≤ infiniteMartin D z :=
  ((D 0).finiteMartin_nonneg z).trans (finiteMartin_le_infiniteMartin D hG 0 z)

include hG in
theorem infiniteMartin_le_uniform (z : ℂ) : infiniteMartin D z≤Real.sqrt ‖z‖+1+G/2 :=
  ciSup_le (fun n => (D n).finiteMartin_le_uniform (hG n) z)

include ha hb hG

theorem tendsto_finiteMartin_infiniteMartin (z : ℂ) :
    Tendsto (fun n => (D n).finiteMartin z) atTop (𝓝 (infiniteMartin D z)) :=
  tendsto_atTop_ciSup (monotone_labeled_prefix_finiteMartin enum D labels ha hb z)
    (finiteMartin_range_bddAbove D hG z)

theorem harmonicOnNhd_infiniteMartin (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) :
    HarmonicOnNhd (infiniteMartin D) (realCarrier E)ᶜ :=
  harmonicOnNhd_ciSup_of_monotone_exhaustion
    (fun z _ => monotone_labeled_prefix_finiteMartin enum D labels ha hb z)
    (fun z _ => finiteMartin_range_bddAbove D hG z)
    (eventually_harmonic_labeled_prefix_finiteMartin enum D labels ha hb hE hmin hU)

omit hG in
theorem infiniteMartin_zero_on_original (hmin : IsLeast E 0) {z : ℂ} (hz : z∈realCarrier E) :
    infiniteMartin D z=0 := by
  have hzero (n : ℕ) : (D n).finiteMartin z=0 :=
    (D n).finiteMartin_zero_on_spectrum ⟨hz.1,
      labeled_prefix_bands_contains_original hmin enum D labels ha hb n hz.2⟩
  simp only [infiniteMartin,hzero,ciSup_const]

theorem tendsto_infiniteMartin_zero_at_original (hE : IsClosed E) (hmin : IsLeast E 0)
    {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {ξ : ℂ} (hξ : ξ∈realCarrier E) : Tendsto (infiniteMartin D) (𝓝 ξ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have hsubset n := labeled_prefix_bands_contains_original hmin enum D labels ha hb n
  obtain ⟨delta,hdelta,hsmall⟩ := exists_uniform_finiteMartin_boundary_modulus hE D hG hsubset hk hk1
    (hden ξ.re hξ.2) (half_pos hepsilon)
  have hre : ξ=(ξ.re:ℂ) := Complex.ext (by simp) (by simp [hξ.1])
  filter_upwards [ball_mem_nhds ξ hdelta] with z hz
  have hdist : ‖z-(ξ.re:ℂ)‖≤delta := by
    have hdz : ‖z-ξ‖<delta := by simpa only [mem_ball,dist_eq_norm] using hz
    rw [← hre]
    exact hdz.le
  have hbound : infiniteMartin D z≤epsilon/2 := ciSup_le (fun n => (hsmall n z hdist).le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (infiniteMartin_nonneg D hG z)]
  linarith

theorem continuous_infiniteMartin (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    Continuous (infiniteMartin D) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z∈realCarrier E
  · have hlim := tendsto_infiniteMartin_zero_at_original enum D labels ha hb hG hE hmin hk hk1 hden hz
    change Tendsto (infiniteMartin D) (𝓝 z) (𝓝 (infiniteMartin D z))
    rw [infiniteMartin_zero_on_original enum D labels ha hb hmin hz]
    exact hlim
  · exact (harmonicOnNhd_infiniteMartin enum D labels ha hb hG hE hmin hU z hz).1.continuousAt

theorem exists_positive_infiniteMartin_in_gap (j : ℕ) :
    ∃x∈(enum j).carrier, 0 < infiniteMartin D (x:ℂ) := by
  let i : Fin (j+1) := labels (j+1) ⟨j,Nat.lt_succ_self j⟩
  let x : ℝ := (D (j+1)).criticalRoot i
  have hx : x∈(enum j).carrier := by
    have h := (D (j+1)).criticalRoot_mem i
    simpa only [i,ha,hb] using h
  have htip : (D (j+1)).finiteMartin (x:ℂ)=(D (j+1)).finiteSlitHeight i := by
    rw [(D (j+1)).finiteMartin_eq_im (by simp),
      (D (j+1)).finiteQuasimomentumExtension_ofReal,
      show x=(D (j+1)).criticalRoot i by rfl,
      (D (j+1)).finiteBoundary_critical]
    simp
  refine ⟨x,hx,?_⟩
  exact ((D (j+1)).finiteSlitHeight_pos i).trans_le
    (htip ▸ finiteMartin_le_infiniteMartin D hG (j+1) (x:ℂ))

#print axioms finiteMartin_range_bddAbove
#print axioms finiteMartin_le_infiniteMartin
#print axioms infiniteMartin_nonneg
#print axioms infiniteMartin_le_uniform
#print axioms tendsto_finiteMartin_infiniteMartin
#print axioms harmonicOnNhd_infiniteMartin
#print axioms infiniteMartin_zero_on_original
#print axioms tendsto_infiniteMartin_zero_at_original
#print axioms continuous_infiniteMartin
#print axioms exists_positive_infiniteMartin_in_gap

end Cantor.InverseSpectral.Realization.Boundary
