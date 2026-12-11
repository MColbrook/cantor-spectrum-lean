module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive finite-gap Abel moment matrices

The real finite-gap Abel map has one weighted moment column for each ordered
gap. Its period matrix is nonsingular because a product integral of its
pointwise weighted Vandermonde determinant is strictly positive.

The determinant/Fubini argument adapts the canonical Tau Ceti Andréief proof
(`MeasureTheory.Integral.Determinant.Andreief`, Apache-2.0) to different measures
in the different columns. Mathlib supplies the actual Vandermonde formula and
finite-product Fubini theorem.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal

theorem integrable_evaluation_det
    {N : ℕ} {X : Type*} [MeasurableSpace X] {nu : Fin N → Measure X}
    [∀ j, SigmaFinite (nu j)] {phi : Fin N → Fin N → X → ℝ}
    (hphi : ∀ i j, Integrable (phi i j) (nu j)) :
    Integrable (fun x : Fin N → X => (Matrix.of fun i j => phi i j (x j)).det) (Measure.pi nu) := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply integrable_finsetSum
  intro sigma _
  exact (Integrable.fintype_prod (fun j => hphi (sigma j) j)).const_mul _

theorem integral_evaluation_det
    {N : ℕ} {X : Type*} [MeasurableSpace X] {nu : Fin N → Measure X}
    [∀ j, SigmaFinite (nu j)] {phi : Fin N → Fin N → X → ℝ}
    (hphi : ∀ i j, Integrable (phi i j) (nu j)) :
    (∫ x : Fin N → X, (Matrix.of fun i j => phi i j (x j)).det ∂Measure.pi nu) =
      (Matrix.of fun i j => ∫ t, phi i j t ∂nu j).det := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro sigma _
    rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro sigma _
    exact (Integrable.fintype_prod (fun j => hphi (sigma j) j)).const_mul _

theorem det_weighted_vandermonde_pos {N : ℕ} {v w : Fin N → ℝ}
    (hv : StrictMono v) (hw : ∀ j, 0<w j) :
    0<(Matrix.of fun i j : Fin N => v j^(i : ℕ)*w j).det := by
  have heq : (Matrix.of fun i j : Fin N => v j^(i : ℕ)*w j) =
      (Matrix.vandermonde v).transpose * Matrix.diagonal w := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.vandermonde_apply]
  rw [heq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_vandermonde]
  apply mul_pos
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    exact sub_pos.mpr (hv (Finset.mem_Ioi.mp hj))
  · exact Finset.prod_pos (fun j _ => hw j)

/-- Positivity of the actual weighted moment matrix for ordered, disjoint
node ranges and positive weights. In finite-gap Abel coordinates these are
the gap columns and their positive branch weights. -/
theorem det_moment_matrix_pos
    {N : ℕ} {X : Type*} [MeasurableSpace X] {nu : Fin N → Measure X}
    [∀ j, SigmaFinite (nu j)] {node weight : Fin N → X → ℝ}
    (hnu : ∀ j, 0<nu j univ)
    (hnode : ∀ x : Fin N → X, StrictMono (fun j => node j (x j)))
    (hweight : ∀ j t, 0<weight j t)
    (hint : ∀ i j : Fin N, Integrable (fun t => node j t^(i : ℕ)*weight j t) (nu j)) :
    0<(Matrix.of fun i j : Fin N => ∫ t, node j t^(i : ℕ)*weight j t ∂nu j).det := by
  classical
  rw [← integral_evaluation_det hint]
  have hpos (x : Fin N → X) :
      0<(Matrix.of fun i j : Fin N => node j (x j)^(i : ℕ)*weight j (x j)).det :=
    det_weighted_vandermonde_pos (hnode x) (fun j => hweight j (x j))
  apply (integral_pos_iff_support_of_nonneg (fun x => (hpos x).le)
    (integrable_evaluation_det hint)).mpr
  have hs : Function.support (fun x : Fin N → X =>
      (Matrix.of fun i j : Fin N => node j (x j)^(i : ℕ)*weight j (x j)).det) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (hpos x).ne'
  rw [hs, Measure.pi_univ]
  exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr (fun j _ => (hnu j).ne'))

#print axioms integrable_evaluation_det
#print axioms integral_evaluation_det
#print axioms det_weighted_vandermonde_pos
#print axioms det_moment_matrix_pos

end Cantor.InverseSpectral.Realization
