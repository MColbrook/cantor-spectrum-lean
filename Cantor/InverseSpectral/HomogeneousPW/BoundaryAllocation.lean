module

public import Cantor.InverseSpectral.HomogeneousPW.IntervalPacking
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Finite bounded-overlap boundary allocation

The measure-theoretic step of Jones--Marshall (1985), Lemma 3.2. A local
multiplicity cutoff retains at least half the supplied boundary mass and
bounds the global overlap. The local packing input is explicitly geometric;
this auxiliary alone does not assert harmonic-measure or slit-height bounds.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory
open scoped BigOperators ENNReal

variable {J : Type*} [Fintype J] [DecidableEq J]

def localMultiplicity (r : J → ℝ) (U : J → Set ℝ) (j : J) (x : ℝ) : ℝ := by
  classical
  exact ∑ k : J, if r k≤r j then (U k).indicator (fun _ => (1:ℝ)) x else 0

theorem localMultiplicity_nonneg (r : J → ℝ) (U : J → Set ℝ) (j : J) (x : ℝ) :
    0≤localMultiplicity r U j x := by
  classical
  unfold localMultiplicity
  exact Finset.sum_nonneg fun k _ => by simp only [Set.indicator_apply]; split_ifs <;> norm_num

theorem measurable_localMultiplicity (r : J → ℝ) (U : J → Set ℝ)
    (hU : ∀j, MeasurableSet (U j)) (j : J) : Measurable (localMultiplicity r U j) := by
  classical
  unfold localMultiplicity
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact measurable_const.indicator (hU k)
  · exact measurable_const

def allocatedBoundary (E : Set ℝ) (r : J → ℝ) (U : J → Set ℝ) (L : ℝ) (j : J) : Set ℝ :=
  (E∩U j)∩{x | localMultiplicity r U j x<L}

theorem allocatedBoundary_overlap (E : Set ℝ) (r : J → ℝ) (U : J → Set ℝ)
    {L : ℝ} (hL : 0<L) (x : ℝ) :
    (∑j : J, (allocatedBoundary E r U L j).indicator (fun _ => (1:ℝ)) x)≤L := by
  classical
  let S : Finset J := Finset.univ.filter (fun j => x∈allocatedBoundary E r U L j)
  have hsum : (∑j : J, (allocatedBoundary E r U L j).indicator (fun _ => (1:ℝ)) x)=
      ∑j∈S, (1:ℝ) := by
    simp [S,Set.indicator_apply,Finset.sum_filter]
  rw [hsum]
  by_cases hS : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := S.exists_max_image r hS
    have hjA : x∈allocatedBoundary E r U L j := (Finset.mem_filter.mp hj).2
    have hcount : (∑k∈S, (1:ℝ))≤localMultiplicity r U j x := by
      unfold localMultiplicity
      calc
        _ = ∑k∈S, if r k≤r j then (U k).indicator (fun _ => (1:ℝ)) x else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkA : x∈allocatedBoundary E r U L k := (Finset.mem_filter.mp hk).2
          simp only [if_pos (hmax k hk),Set.indicator_of_mem hkA.1.2]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by
          simp only [Set.indicator_apply]; split_ifs <;> norm_num)
    exact hcount.trans hjA.2.le
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
    exact hL.le

theorem allocatedBoundary_large_mass (E : Set ℝ) (hE : MeasurableSet E)
    (r : J → ℝ) (U : J → Set ℝ) (hU : ∀j, MeasurableSet (U j))
    (hfinite : ∀j, volume (U j)≠∞) {kappa : ℝ} (hkappa : 0<kappa)
    (hr : ∀j, 0<r j)
    (hmass : ∀j, kappa*r j≤volume.real (E∩U j))
    (hint : ∀j, IntegrableOn (localMultiplicity r U j) (U j))
    (hpack : ∀j, (∫x in U j, localMultiplicity r U j x)≤20*r j) :
    ∀j, MeasurableSet (allocatedBoundary E r U (40/kappa) j) ∧
      allocatedBoundary E r U (40/kappa) j⊆E∩U j ∧
      kappa*r j/2≤volume.real (allocatedBoundary E r U (40/kappa) j) := by
  intro j
  let bad : Set ℝ := {x | 40/kappa≤localMultiplicity r U j x}
  have hbad : MeasurableSet bad := measurableSet_le measurable_const (measurable_localMultiplicity r U hU j)
  have hgood : MeasurableSet (allocatedBoundary E r U (40/kappa) j) :=
    (hE.inter (hU j)).inter (measurableSet_lt (measurable_localMultiplicity r U hU j) measurable_const)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ:=volume.restrict (U j))
    (Filter.Eventually.of_forall (localMultiplicity_nonneg r U j)) (hint j) (40/kappa)
  have hbadmass : volume.real (bad∩U j)≤kappa*r j/2 := by
    have hre : (volume.restrict (U j)).real bad=volume.real (bad∩U j) := by
      simp only [Measure.real,Measure.restrict_apply hbad]
    rw [hre] at hmark
    have hscale : 0<40/kappa := div_pos (by norm_num) hkappa
    have hprod : (40/kappa)*(kappa*r j/2)=20*r j := by field_simp; ring
    have hm := hmark.trans (hpack j)
    rw [← hprod] at hm
    exact (mul_le_mul_iff_right₀ hscale).mp hm
  have hcover : E∩U j⊆allocatedBoundary E r U (40/kappa) j∪(bad∩U j) := by
    intro x hx
    by_cases hgoodx : localMultiplicity r U j x<40/kappa
    · exact Or.inl ⟨hx,hgoodx⟩
    · exact Or.inr ⟨le_of_not_gt hgoodx,hx.2⟩
  have hunion : volume (allocatedBoundary E r U (40/kappa) j∪(bad∩U j))≠∞ :=
    measure_ne_top_of_subset (union_subset (fun _ hx => hx.1.2) inter_subset_right) (hfinite j)
  have hsize := (hmass j).trans ((measureReal_mono hcover hunion).trans
    (measureReal_union_le _ _))
  refine ⟨hgood,inter_subset_left,?_⟩
  linarith

#print axioms localMultiplicity_nonneg
#print axioms measurable_localMultiplicity
#print axioms allocatedBoundary_overlap
#print axioms allocatedBoundary_large_mass

end Cantor.InverseSpectral.HomogeneousPW
