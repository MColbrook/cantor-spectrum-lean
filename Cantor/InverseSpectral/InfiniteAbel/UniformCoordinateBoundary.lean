module

public import Cantor.InverseSpectral.InfiniteAbel.CoordinateBoundaryDecay
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # A genuine common boundary modulus for finite approximating coordinates

Only the selected physical gap's endpoints are held fixed. Other finite
gaps and their count may vary. Inclusion of the original homogeneous set
and the proved actual coordinate estimates give one modulus for the
entire family, including both endpoints of the selected gap.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_uniform_normalizedCoordinate_boundary_modulus {E : Set ℝ} (hE : IsClosed E)
    {K : ℕ→ℕ} (D : ∀n,FiniteGapData (K n)) (j : ∀n,Fin (K n)) {a b c kappa : ℝ}
    (ha : ∀n,(D n).left (j n)=a) (hb : ∀n,(D n).right (j n)=b)
    (hsub : ∀n,E⊆(D n).finiteBands) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))
    {epsilon : ℝ} (hepsilon : 0<epsilon) :
    ∃delta : ℝ,0<delta ∧ ∀n : ℕ,∀z : ℂ,‖z-(c:ℂ)‖≤delta →
      |(D n).normalizedHarmonicCoordinate (j n) z-(if b≤c then (1:ℝ) else 0)|<epsilon := by
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator kappa
  have hq : q∈Ioo (0:ℝ) 1 := densityBarrier_contraction_mem_Ioo hk hk1
  have hpow : Tendsto (fun m : ℕ=>q^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  obtain ⟨m,hm⟩ := ((tendsto_order.mp hpow).2 epsilon hepsilon).exists
  by_cases hcb : c<b
  · refine ⟨((b-c)/2)/(8:ℝ)^m,by positivity,fun n z hz=>?_⟩
    have hc : c<(D n).right (j n) := by simpa only [hb] using hcb
    have hdec := (D n).normalizedCoordinate_left_boundary_decay hE (hsub n) (j n)
      hc hk hk1 hden m z (by simpa only [hb] using hz)
    rw [ite_eq_right (not_le.mpr hcb),sub_zero,
      abs_of_nonneg ((D n).normalizedHarmonicCoordinate_nonneg (j n) z)]
    exact hdec.trans_lt hm
  · have hbc : b≤c := le_of_not_gt hcb
    have hab : a<b := by simpa only [ha,hb] using (D 0).width_pos (j 0)
    have hac : a<c := hab.trans_le hbc
    refine ⟨((c-a)/2)/(8:ℝ)^m,by positivity,fun n z hz=>?_⟩
    have hc : (D n).left (j n)<c := by simpa only [ha] using hac
    have hdec := (D n).normalizedCoordinate_right_boundary_decay hE (hsub n) (j n)
      hc hk hk1 hden m z (by simpa only [ha] using hz)
    rw [ite_eq_left hbc,abs_of_nonpos (sub_nonpos.mpr ((D n).normalizedHarmonicCoordinate_le_one (j n) z))]
    convert hdec.trans_lt hm using 1 <;> ring

#print axioms exists_uniform_normalizedCoordinate_boundary_modulus

end Cantor.InverseSpectral.InfiniteAbel
