module

public import Cantor.InverseSpectral.InfiniteAbel.ExtendedFiniteCoordinates

/-! # Actual countably extended moving coordinates converge to original coordinates

The genus tends to infinity and every physical endpoint converges. A
temporary index in the finite family is used only at its finitely many
unretained stages. The proved moving-coordinate theorem then gives
genuine locally uniform convergence of the actual zero-extended family.
Only the concrete corrected-Martin and endpoint limits remain inputs.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

theorem tendstoLocallyUniformly_extendedFiniteCoordinate {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ ≃ ComplementaryGap E) (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)
    {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hNpos : ∀ n, 0 < N n)
    (K : ∀ n, FiniteGapData (N n)) (perms : ∀ n, Fin (N n) ≃ Fin (N n))
    (hleft : ∀ j, Tendsto (fun n => extendedFiniteLeft K perms n j) atTop (𝓝 (enum j).left))
    (hright : ∀ j, Tendsto (fun n => extendedFiniteRight K perms n j) atTop (𝓝 (enum j).right))
    (hMconv : TendstoLocallyUniformly (fun n => (K n).finiteMartin) (infiniteMartin D) atTop) (k : ℕ) :
    TendstoLocallyUniformly (fun n => extendedFiniteCoordinate K perms n k)
      (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden k) atTop := by
  classical
  let idx (l n : ℕ) : Fin (N n) := if h : l < N n then perms n ⟨l, h⟩ else ⟨0, hNpos n⟩
  have hl (l : ℕ) : Tendsto (fun n => (K n).left (idx l n)) atTop (𝓝 (enum l).left) := by
    have heq : (fun n => (K n).left (idx l n)) =ᶠ[atTop] (fun n => extendedFiniteLeft K perms n l) := by
      filter_upwards [hN.eventually_gt_atTop l] with n hn
      simp only [idx, extendedFiniteLeft, dif_pos hn]
    exact (tendsto_congr' heq).mpr (hleft l)
  have hr (l : ℕ) : Tendsto (fun n => (K n).right (idx l n)) atTop (𝓝 (enum l).right) := by
    have heq : (fun n => (K n).right (idx l n)) =ᶠ[atTop] (fun n => extendedFiniteRight K perms n l) := by
      filter_upwards [hN.eventually_gt_atTop l] with n hn
      simp only [idx, extendedFiniteRight, dif_pos hn]
    exact (tendsto_congr' heq).mpr (hright l)
  have hgap : ∀ g : ComplementaryGap E, ∃ i : ∀ n, Fin (N n),
      Tendsto (fun n => (K n).left (i n)) atTop (𝓝 g.left) ∧
        Tendsto (fun n => (K n).right (i n)) atTop (𝓝 g.right) := by
    intro g
    refine ⟨idx (enum.symm g), ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hl (enum.symm g)
    · simpa only [Equiv.apply_symm_apply] using hr (enum.symm g)
  have hconv := tendstoLocallyUniformly_moving_finite_coordinate hE hmin hU enum D labels ha hb hG
    hk hk1 hden K hgap hMconv k (idx k) (hl k) (hr k)
  apply hconv.congr_inseparable
  filter_upwards [hN.eventually_gt_atTop k] with n hn z
  apply Inseparable.of_eq
  simp only [idx, extendedFiniteCoordinate, dif_pos hn]

#print axioms tendstoLocallyUniformly_extendedFiniteCoordinate

end Cantor.InverseSpectral.InfiniteAbel
