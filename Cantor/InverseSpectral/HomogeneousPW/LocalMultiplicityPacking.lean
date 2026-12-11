module

public import Cantor.InverseSpectral.HomogeneousPW.BoundaryAllocation

/-! # Actual local multiplicity estimates for disjoint inner intervals -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory
open scoped BigOperators ENNReal

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem integrableOn_localMultiplicity (r : J → ℝ) (U : J → Set ℝ)
    (hU : ∀j, MeasurableSet (U j)) (hfinite : ∀j, volume (U j)≠∞) (j : J) :
    IntegrableOn (localMultiplicity r U j) (U j) := by
  classical
  letI : IsFiniteMeasure (volume.restrict (U j)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr (hfinite j)⟩
  unfold localMultiplicity
  apply integrable_finsetSum
  intro k _
  split_ifs
  · exact (integrable_const (1:ℝ)).indicator (hU k)
  · exact integrable_zero _ _ _

theorem integral_localMultiplicity (r : J → ℝ) (U : J → Set ℝ)
    (hU : ∀j, MeasurableSet (U j)) (hfinite : ∀j, volume (U j)≠∞) (j : J) :
    (∫x in U j, localMultiplicity r U j x)=
      ∑k : J, if r k≤r j then volume.real (U k∩U j) else 0 := by
  classical
  letI : IsFiniteMeasure (volume.restrict (U j)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr (hfinite j)⟩
  have hterm (k : J) : Integrable
      (fun x => if r k≤r j then (U k).indicator (fun _ => (1:ℝ)) x else 0)
      (volume.restrict (U j)) := by
    split_ifs
    · exact (integrable_const (1:ℝ)).indicator (hU k)
    · exact integrable_zero _ _ _
  change (∫x in U j, ∑k : J, if r k≤r j then (U k).indicator (fun _ => (1:ℝ)) x else 0)=_
  rw [integral_finsetSum _ (fun k _ => hterm k)]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · rw [integral_indicator (hU k)]
    simp [Measure.real,Measure.restrict_apply (hU k),inter_comm]
  · simp

def doubledInterval (c r : J → ℝ) (j : J) : Set ℝ := Ioo (c j-2*r j) (c j+2*r j)

theorem volume_doubledInterval (c r : J → ℝ) (j : J) :
    volume (doubledInterval c r j)=ENNReal.ofReal (4*r j) := by
  rw [doubledInterval,Real.volume_Ioo]
  congr 1
  ring

theorem integral_localMultiplicity_le_twenty (c r : J → ℝ) (hr : ∀j, 0<r j)
    (hd : Pairwise (fun i j => Disjoint
      (Ioo (c i-r i) (c i+r i)) (Ioo (c j-r j) (c j+r j)))) (j : J) :
    (∫x in doubledInterval c r j, localMultiplicity r (doubledInterval c r) j x)≤20*r j := by
  classical
  let U := doubledInterval c r
  have hU (k : J) : MeasurableSet (U k) := measurableSet_Ioo
  have hf (k : J) : volume (U k)≠∞ := by rw [volume_doubledInterval]; exact ENNReal.ofReal_ne_top
  rw [integral_localMultiplicity r U hU hf j]
  let S : Finset J := Finset.univ.filter (fun k => r k≤r j ∧ (U k∩U j).Nonempty)
  have heq : (∑k : J, if r k≤r j then volume.real (U k∩U j) else 0)=
      ∑k∈S, volume.real (U k∩U j) := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hsmall : r k≤r j
    · by_cases hmeet : (U k∩U j).Nonempty
      · simp [hsmall,hmeet]
      · have hempty : U k∩U j=∅ := not_nonempty_iff_eq_empty.mp hmeet
        simp [hsmall,hmeet,hempty]
    · simp [hsmall]
  rw [heq]
  calc
    _ ≤ ∑k∈S, 4*r k := by
      apply Finset.sum_le_sum
      intro k _
      have hmono : volume.real (U k∩U j)≤volume.real (U k) :=
        measureReal_mono inter_subset_left (hf k)
      dsimp only [U] at hmono
      simpa only [Measure.real,volume_doubledInterval,
        ENNReal.toReal_ofReal (by linarith [hr k] : 0≤4*r k)] using hmono
    _ ≤ 20*r j := sum_doubled_diameters_near S c r (fun k _ => hr k)
      (fun a _ b _ hab => hd hab) (hr j)
      (fun k hk => (Finset.mem_filter.mp hk).2.1)
      (fun k hk => (Finset.mem_filter.mp hk).2.2)

#print axioms integrableOn_localMultiplicity
#print axioms integral_localMultiplicity
#print axioms volume_doubledInterval
#print axioms integral_localMultiplicity_le_twenty

end Cantor.InverseSpectral.HomogeneousPW
