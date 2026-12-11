module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenMonotonicity
public import Cantor.InverseSpectral.InfiniteAbel.PrefixCoordinates

/-! # Constructed original-domain Green exhaustion from actual finite kernels

Stages whose real pole is not yet in the finite Denjoy domain are zero.
All later stages are the genuine unbounded finite Green kernels. Actual
spectral inclusion proves monotonicity. A fixed positive boundary piece
supplies the same explicit logarithmic majorant for every genus, giving
pointwise boundedness and the genuine supremum limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

def originalGreenStage (D : ∀ n, FiniteGapData n) (p : ℝ) (n : ℕ) (z : ℂ) : ℝ := by
  classical
  exact if (p : ℂ) ∈ (D n).unboundedDenjoyDomain then (D n).finiteDenjoyGreen p z else 0

def originalDenjoyGreen (D : ∀ n, FiniteGapData n) (p : ℝ) (z : ℂ) : ℝ :=
  ⨆ n, originalGreenStage D p n z

theorem originalGreenStage_nonneg (D : ∀ n, FiniteGapData n) (p : ℝ) (n : ℕ) (z : ℂ) :
    0 ≤ originalGreenStage D p n z := by
  classical
  unfold originalGreenStage
  split_ifs with hp
  · exact (D n).finiteDenjoyGreen_nonneg hp z
  · exact le_rfl

theorem originalGreenStage_self (D : ∀ n, FiniteGapData n) (p : ℝ) (n : ℕ) :
    originalGreenStage D p n (p : ℂ) = 0 := by
  classical
  simp [originalGreenStage, FiniteGapData.finiteDenjoyGreen, FiniteGapData.denjoyGreenStage]

theorem monotone_originalGreenStage {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right) (p : ℝ) (z : ℂ) :
    Monotone (fun n => originalGreenStage D p n z) := by
  classical
  intro n m hnm
  have hsub := antitone_labeled_prefix_finiteBands enum D labels ha hb hnm
  by_cases hp : (p : ℂ) ∈ (D n).unboundedDenjoyDomain
  · have hpm : (p : ℂ) ∈ (D m).unboundedDenjoyDomain := fun h => hp ⟨h.1, hsub h.2⟩
    simp only [originalGreenStage, ite_eq_left hp, ite_eq_left hpm]
    exact (D n).finiteDenjoyGreen_le_of_spectrum_subset (D m) hsub hp z
  · simp only [originalGreenStage, ite_eq_right hp]
    exact originalGreenStage_nonneg D p m z

theorem originalGreenStage_le_logGreenMajorant (D : ∀ n, FiniteGapData n)
    {A : Set ℝ} (hA : MeasurableSet A) {p d : ℝ} (hd : 0 < d)
    (hsub : ∀ n, A ⊆ (D n).finiteBands) (hinterval : A ⊆ Icc (p-2*d) (p+2*d))
    (hm : 0 < volume.real A) (n : ℕ) {z : ℂ} (hz : z ≠ (p : ℂ)) :
    originalGreenStage D p n z ≤ logGreenMajorant A p d z := by
  classical
  unfold originalGreenStage
  split_ifs with hp
  · exact (D n).finiteDenjoyGreen_le_logGreenMajorant hA hd
      (fun x hx => ⟨hsub n hx, hinterval hx⟩) hm hp hz
  · exact logGreenMajorant_nonneg hA hd hinterval hm hz

theorem bddAbove_originalGreenStages (D : ∀ n, FiniteGapData n)
    {A : Set ℝ} (hA : MeasurableSet A) {p d : ℝ} (hd : 0 < d)
    (hsub : ∀ n, A ⊆ (D n).finiteBands) (hinterval : A ⊆ Icc (p-2*d) (p+2*d))
    (hm : 0 < volume.real A) (z : ℂ) :
    BddAbove (range (fun n => originalGreenStage D p n z)) := by
  by_cases hz : z = (p : ℂ)
  · refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    rw [hz]
    change originalGreenStage D p n (p : ℂ) ≤ 0
    rw [originalGreenStage_self]
  · refine ⟨logGreenMajorant A p d z, ?_⟩
    rintro y ⟨n, rfl⟩
    exact originalGreenStage_le_logGreenMajorant D hA hd hsub hinterval hm n hz

#print axioms originalGreenStage_nonneg
#print axioms originalGreenStage_self
#print axioms monotone_originalGreenStage
#print axioms originalGreenStage_le_logGreenMajorant
#print axioms bddAbove_originalGreenStages

end Cantor.InverseSpectral.InfiniteAbel
