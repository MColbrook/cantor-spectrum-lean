module

public import Cantor.InverseSpectral.HomogeneousPW.GreenPerronComparison

/-! # A genuine uniform finite Green budget from homogeneity

The constant is uniform in the finite spectral data and number of gaps.
The Green kernel is evaluated with its pole at each actual critical
point. Symmetry is a separate theorem. This is a fixed interior-pole
Green estimate, not yet summability of unweighted Martin/slit heights.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators Cantor.InverseSpectral.Realization
open scoped Topology ENNReal BigOperators

theorem half_ball_subset_gapBox (c : ℝ) {d : ℝ} (hd : 0<d) :
    closedBall (c:ℂ) (d/2)⊆gapBox c d := by
  intro z hz
  have hn := mem_closedBall_iff_norm.mp hz
  have hre : |z.re-c|≤‖z-(c:ℂ)‖ := by simpa only [sub_re,ofReal_re] using abs_re_le_norm (z-(c:ℂ))
  have him : |z.im|≤‖z-(c:ℂ)‖ := by simpa only [sub_im,ofReal_im,sub_zero] using abs_im_le_norm (z-(c:ℂ))
  exact ⟨by linarith,by linarith⟩

theorem exists_universal_finite_green_budget_constant :
    ∃a : ℝ,0<a ∧ ∀ (N : ℕ) (D : FiniteGapData N) (kappa : ℝ),0<kappa →
      (∀x∈D.finiteBands,∀r : ℝ,0<r →
        ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r))) →
      ∃R0 : ℝ,0<R0 ∧ ∀R : ℝ,R0≤R →
        (∀j : Fin N,∀p∈D.boundedDenjoyDomain R,D.criticalRadius j/2<dist p (D.criticalRoot j:ℂ) →
          perronGreen (D.boundedDenjoyDomain R) (D.criticalRoot j:ℂ) p≤
            ((1+|Real.log (80/kappa)|)/(a*kappa))*
              D.boundedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) p) ∧
        (∀p∈D.boundedDenjoyDomain R,(∀j : Fin N,D.criticalRadius j/2<dist p (D.criticalRoot j:ℂ)) →
          (∑j : Fin N,perronGreen (D.boundedDenjoyDomain R) (D.criticalRoot j:ℂ) p)≤
            ((1+|Real.log (80/kappa)|)/(a*kappa))*(40/kappa)) := by
  obtain ⟨a,ha,halloc⟩ := exists_universal_actual_perron_allocation_constant
  refine ⟨a,ha,?_⟩
  intro N D kappa hkappa hden
  obtain ⟨R1,hR1,hlower⟩ := halloc N D kappa hkappa hden
  obtain ⟨hprops,hoverlap⟩ := D.criticalAllocatedBoundary_properties hkappa hden
  let B : Fin N→ℝ := fun j=>|D.criticalRoot j|+3*D.criticalRadius j+1
  let R0 := max R1 (2+∑j : Fin N,max (B j) 0)
  have hR0 : 0<R0 := lt_of_lt_of_le (by positivity : 0<2+∑j : Fin N,max (B j) 0) (le_max_right _ _)
  refine ⟨R0,hR0,?_⟩
  intro R hR
  have hR1R : R1≤R := (le_max_left _ _).trans hR
  have hlarge (j : Fin N) : |D.criticalRoot j|+3*D.criticalRadius j<R := by
    have hsingle : max (B j) 0≤∑k : Fin N,max (B k) 0 :=
      Finset.single_le_sum (fun k _=>le_max_right _ _) (Finset.mem_univ j)
    have hj := (le_max_left (B j) 0).trans hsingle
    have hsum := (le_max_right R1 (2+∑k : Fin N,max (B k) 0)).trans hR
    dsimp [B] at hj
    linarith
  let C := (1+|Real.log (80/kappa)|)/(a*kappa)
  have hC : 0≤C := by dsimp [C];positivity
  have hcompare (j : Fin N) {p : ℂ} (hp : p∈D.boundedDenjoyDomain R)
      (hpr : D.criticalRadius j/2<dist p (D.criticalRoot j:ℂ)) :
      perronGreen (D.boundedDenjoyDomain R) (D.criticalRoot j:ℂ) p≤
        C*D.boundedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) p := by
    have hd := D.criticalRadius_pos j
    have hball : closedBall (D.criticalRoot j:ℂ) (D.criticalRadius j/2)⊆D.boundedDenjoyDomain R :=
      (half_ball_subset_gapBox _ hd).trans (D.critical_gapBox_subset_boundedDenjoyDomain j (hlarge j))
    have hcp : (D.criticalRoot j:ℂ)∈D.boundedDenjoyDomain R := hball (mem_closedBall_self (by positivity))
    apply perronGreen_le_mul_of_circle (D.isOpen_boundedDenjoyDomain R) (D.isBounded_boundedDenjoyDomain R)
      (D.boundedDenjoyDomain_barriers R) (half_pos hd) hball (D.boundedDenjoyPerron_harmonic R _)
      (fun z hz=>D.boundedDenjoyPerron_nonneg R _ (subset_closure hz)) hC ?_ hp hpr
    intro z hz
    have hzball := sphere_subset_closedBall hz
    have hAprops := hprops j
    have hsubI : D.criticalAllocatedBoundary kappa j⊆D.finiteBands∩
        Icc (D.criticalRoot j-2*D.criticalRadius j) (D.criticalRoot j+2*D.criticalRadius j) := by
      intro x hx
      exact ⟨(hAprops.2.1 hx).1,Ioo_subset_Icc_self (hAprops.2.1 hx).2⟩
    have hgreen := D.perronGreen_critical_circle_le_density j hAprops.1 hsubI hkappa hAprops.2.2.1
      hcp (hball hzball) (by simpa only [mem_sphere,dist_eq_norm] using hz)
    have hlow := (hlower R hR1R).1 j z hzball
    have hmul : 1+|Real.log (80/kappa)|≤C*D.boundedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) z := by
      calc
        _ =C*(a*kappa) := by dsimp [C];rw [div_mul_cancel₀ _ (mul_ne_zero ha.ne' hkappa.ne')]
        _ ≤_ := mul_le_mul_of_nonneg_left hlow hC
    linarith [le_abs_self (Real.log (80/kappa))]
  refine ⟨fun j p hp hpr=>hcompare j hp hpr,?_⟩
  intro p hp houtside
  calc
    _ ≤∑j : Fin N,C*D.boundedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) p :=
      Finset.sum_le_sum (fun j _=>hcompare j hp (houtside j))
    _ =C*(∑j : Fin N,D.boundedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) p) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤C*(40/kappa) := mul_le_mul_of_nonneg_left ((hlower R hR1R).2 p (subset_closure hp)) hC

#print axioms half_ball_subset_gapBox
#print axioms exists_universal_finite_green_budget_constant

end Cantor.InverseSpectral.HomogeneousPW
