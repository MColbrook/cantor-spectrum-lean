module

public import Cantor.InverseSpectral.Realization.Boundary.CriticalHeightLimit
public import Cantor.MainAssembly.FilledGapHomogeneity
public import Cantor.InverseSpectral.HomogeneousPW.FiniteHeightBudget
public import Cantor.InverseSpectral.HomogeneousPW.FiniteHeightFatou

/-! # Summability of the actual original-set limiting slit heights

The original finite spectra are literal finite filled-gap approximants.
Their uniform homogeneity and physical gap budget discharge the proved
unconditional finite Martin-height estimate. Its actual componentwise
limits are the values of the genuine infinite Martin function at the
constructed critical roots. Canonical real summation then gives a genuine
summable positive height family, without a Parreau-Widom assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right)

include ha hb

theorem labeled_prefix_bands_eq_filledGapSet (n : ℕ) :
    (D n).finiteBands=filledGapSet E (enum '' Iio n) := by
  ext x
  rw [mem_labeled_prefix_finiteBands_iff enum D labels ha hb]
  constructor
  · rintro ⟨hx0,hx⟩
    refine ⟨hx0,?_⟩
    intro hg
    obtain ⟨g,hg⟩ := mem_iUnion.mp hg
    obtain ⟨hgs,hgx⟩ := mem_iUnion.mp hg
    obtain ⟨j,hj,rfl⟩ := hgs
    exact hx j hj hgx
  · rintro ⟨hx0,hx⟩
    refine ⟨hx0,fun j hj hgap => ?_⟩
    exact hx (mem_iUnion.mpr ⟨enum j,mem_iUnion.mpr ⟨⟨j,hj,rfl⟩,hgap⟩⟩)

theorem labeled_prefix_bands_density (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) (n : ℕ) :
    ∀x∈(D n).finiteBands, ∀r : ℝ, 0<r →
      ENNReal.ofReal (((min kappa 1)/2)*r)≤volume ((D n).finiteBands∩Ioo (x-r) (x+r)) := by
  rw [labeled_prefix_bands_eq_filledGapSet enum D labels ha hb n]
  exact filledGapSet_density hE hmin hU hk hden _

omit ha hb in
theorem sum_extendedSlitHeight_eq (n : ℕ) :
    (∑j∈Finset.range n,extendedSlitHeight enum D labels n j)=∑j : Fin n,(D n).finiteSlitHeight j := by
  calc
    _ = ∑j : Fin n,extendedSlitHeight enum D labels n j.val :=
      (Fin.sum_univ_eq_sum_range (fun j => extendedSlitHeight enum D labels n j) n).symm
    _ = ∑j : Fin n,(D n).finiteSlitHeight (labels n j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact extendedSlitHeight_eq enum D labels j.isLt
    _ = _ := (labels n).sum_comp ((D n).finiteSlitHeight)

theorem exists_uniform_labeled_prefix_height_bound (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa G : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hG : ∀n, (∑j : Fin n, ((D n).right j-(D n).left j))≤G) :
    ∃K : ℝ, 0<K ∧ ∀n,(∑j : Fin n,(D n).finiteSlitHeight j)≤K := by
  obtain ⟨K,hK,hbound⟩ := exists_uniform_finite_height_bound
    (kappa:=(min kappa 1)/2)
    (half_pos (lt_min hk (by norm_num))) G
  exact ⟨K,hK,fun n => hbound n (D n)
    (labeled_prefix_bands_density enum D labels ha hb hE hmin hU hk hden n) (hG n)⟩

theorem summable_actual_limiting_slit_heights (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa G : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hG : ∀n, (∑j : Fin n, ((D n).right j-(D n).left j))≤G)
    {s : ℕ→ℕ} (hs : StrictMono s) {c : ℕ→ℝ}
    (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) :
    Summable (fun j => infiniteMartin D (c j:ℂ)) ∧
      ∃K : ℝ,0<K ∧ (∑'j,infiniteMartin D (c j:ℂ))≤K ∧
        ∀n,(∑j : Fin n,(D n).finiteSlitHeight j)≤K := by
  obtain ⟨K,hK,hbound⟩ := exists_uniform_labeled_prefix_height_bound enum D labels ha hb
    hE hmin hU hk hden hG
  obtain ⟨hsum,htotal⟩ := summable_of_nonneg_cofinal_row_budget
    (H:=fun n j => extendedSlitHeight enum D labels (s n) j) hs.tendsto_atTop
    (fun n j => (D (s n)).finiteMartin_nonneg _) (K:=K)
    (fun n => by rw [sum_extendedSlitHeight_eq enum D labels]; exact hbound (s n))
    (tendsto_extendedSlitHeight enum D labels ha hb hG hE hmin hU hk hk1 hden hs hroot)
  exact ⟨hsum,K,hK,htotal,hbound⟩

#print axioms labeled_prefix_bands_eq_filledGapSet
#print axioms labeled_prefix_bands_density
#print axioms sum_extendedSlitHeight_eq
#print axioms exists_uniform_labeled_prefix_height_bound
#print axioms summable_actual_limiting_slit_heights

end Cantor.InverseSpectral.Realization.Boundary
