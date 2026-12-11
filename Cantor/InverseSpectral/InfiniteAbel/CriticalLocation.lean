module

public import Cantor.InverseSpectral.InfiniteAbel.CompactCauchyExterior
public import Cantor.InverseSpectral.InfiniteAbel.KelvinCritical

/-! # Every genuine original Green critical point lies in a physical gap

The actual Cauchy transform excludes nonreal and exterior real critical
points. Kelvin inversion then makes every physical critical point a
strictly positive real resolvent point. The harmonic probability measure
is constructed internally from the original assumptions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem originalKelvinGreen_critical_location {z : ℂ}
    (hz : z∈(realCarrier (compactSpectrum E))ᶜ) (hcrit : fderiv ℝ (originalKelvinGreen D) z=0) :
    z.im=0 ∧ z.re∈Ioo (0 : ℝ) 1 := by
  obtain ⟨mu,hmu⟩ := exists_actual_original_compact_harmonic_measure enum D labels ha hb hE hmin hU hk hk1 hden
  letI : IsProbabilityMeasure mu := hmu.1
  have hK := isCompact_compactSpectrum hE hmin
  have him := originalKelvinGreen_critical_is_real enum D labels ha hb hE hmin hU hk hk1 hden hmu hz hcrit
  have hzR : z=(z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hzero := (originalKelvinGreen_critical_iff_cauchy_zero enum D labels ha hb hE hmin hU hk hk1 hden hmu hz).mp hcrit
  have hzeroR : resolventTransform (compactCauchyMeasure mu) (z.re : ℂ)=0 := by rw [← hzR];exact hzero
  have hne0 : z.re≠0 := by
    intro heq
    apply hz
    refine ⟨him,?_⟩
    rw [heq]
    exact (compactSpectrum_endpoints hmin).1
  have hne1 : z.re≠1 := by
    intro heq
    apply hz
    refine ⟨him,?_⟩
    rw [heq]
    exact (compactSpectrum_endpoints hmin).2
  refine ⟨him,?_,?_⟩
  · by_contra hn
    have hneg : z.re<0 := (lt_or_eq_of_le (le_of_not_gt hn)).resolve_right hne0
    have hpos := re_compactCauchy_pos_left hK
      (fun t ht=>(compactSpectrum_subset_unit_interval hmin ht).1) mu hneg
    rw [hzeroR,zero_re] at hpos
    exact (lt_irrefl _ hpos)
  · by_contra hn
    have hpos : 1<z.re := (lt_or_eq_of_le (le_of_not_gt hn)).resolve_right hne1.symm
    have hneg := re_compactCauchy_neg_right hK
      (fun t ht=>(compactSpectrum_subset_unit_interval hmin ht).2) mu hpos
    rw [hzeroR,zero_re] at hneg
    exact (lt_irrefl _ hneg)

theorem physicalGreen_critical_positive_real {q : ℂ} (hq : q∈(realCarrier E)ᶜ) (hqP : q≠-1)
    (hcrit : fderiv ℝ (originalDenjoyGreen D (-1)) q=0) : q.im=0 ∧ 0<q.re := by
  have hsum : q+1≠0 := by intro heq;apply hqP;linear_combination heq
  let w : ℂ := (q+1)⁻¹
  have hw0 : w≠0 := inv_ne_zero hsum
  have hCoord : kelvinCoordinate w=q := by simp only [w,kelvinCoordinate,inv_inv,add_sub_cancel_right]
  have hwΩ : w∈(realCarrier (compactSpectrum E))ᶜ := by
    intro h
    have hqE := (mem_compactCarrier_iff_kelvinCoordinate hw0).mp h
    rw [hCoord] at hqE
    exact hq hqE
  have hwcrit := (physicalGreen_critical_iff_compact enum D labels ha hb hE hmin hU hk hk1 hden hq hqP).mp hcrit
  have hwLoc := originalKelvinGreen_critical_location enum D labels ha hb hE hmin hU hk hk1 hden hwΩ hwcrit
  have hwR : w=(w.re : ℂ) := Complex.ext (by simp) (by simp [hwLoc.1])
  have hqR : q=((w.re⁻¹-1 : ℝ) : ℂ) := by
    rw [← hCoord,hwR]
    simp only [kelvinCoordinate,ofReal_sub,ofReal_inv,ofReal_one,ofReal_re]
  have hInv : 1<w.re⁻¹ := by
    rw [inv_eq_one_div,lt_div_iff₀ hwLoc.2.1,one_mul]
    exact hwLoc.2.2
  rw [hqR]
  simp only [ofReal_im,ofReal_re]
  exact ⟨trivial,by linarith⟩

#print axioms originalKelvinGreen_critical_location
#print axioms physicalGreen_critical_positive_real

end Cantor.InverseSpectral.InfiniteAbel
