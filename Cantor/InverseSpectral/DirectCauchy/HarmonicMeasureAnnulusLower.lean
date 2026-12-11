module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasurePoissonSets
public import Cantor.InverseSpectral.HomogeneousPW.PoissonLower

/-! # A genuine uniform positive harmonic measure of a carrier annulus

Homogeneity supplies the outer carrier volume; the inner interval has
volume at most half that amount. The literal Poisson kernel and actual
measure comparison then give mass at least kappa/(10*pi), independently
of centre, radius and the actual harmonic-measure construction.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

theorem carrier_annulus_volume_lower {K : Set ℝ} {c R kappa M : ℝ}
    (hk : 0 < kappa) (hR : 0 < R) (hM : 4/kappa ≤ M)
    (hvol : kappa*R ≤ volume.real (K∩ball c R)) :
    kappa*R/2 ≤ volume.real (K∩(ball c R \ ball c (R/M))) := by
  have hMpos : 0 < M := (div_pos (by norm_num) hk).trans_le hM
  have hKM : 4 ≤ kappa*M := by
    simpa only [mul_comm] using (div_le_iff₀ hk).mp hM
  have hsmall : 2*(R/M) ≤ kappa*R/2 := by
    have h := (div_le_iff₀ hMpos).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hKM hR.le] : 2*R ≤ (kappa*R/2)*M)
    simpa only [mul_div_assoc] using h
  let S : Set ℝ := K∩ball c R
  have hfin : volume S ≠ ∞ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hpart := measureReal_inter_add_sdiff (μ:=volume) (s:=S) (t:=ball c (R/M))
    measurableSet_ball hfin
  have heq : S \ ball c (R/M)=K∩(ball c R \ ball c (R/M)) := by ext t; simp [S,and_assoc]
  rw [heq] at hpart
  have hinner : volume.real (S∩ball c (R/M)) ≤ 2*(R/M) := by
    have h := measureReal_mono (μ:=volume) (s₁:=S∩ball c (R/M)) (s₂:=ball c (R/M))
      inter_subset_right measure_ball_lt_top.ne
    rw [Real.volume_real_ball (div_nonneg hR.le hMpos.le)] at h
    exact h
  change kappa*R ≤ volume.real S at hvol
  linarith

theorem actual_point_harmonic_measure_annulus_lower {K : Set ℝ} (hK : MeasurableSet K)
    (hpositive : ∀f : C(K,ℝ), (∀x,0 ≤ f x) →
      ∃W : BoundedDirichletInfinityWitness K f, ∀z,0 ≤ W.extension z)
    {c R kappa M : ℝ} (hk : 0 < kappa) (hR : 0 < R) (hM : 4/kappa ≤ M)
    (hvol : kappa*R ≤ volume.real (K∩ball c R))
    (mu : Measure K) (hmu : IsHarmonicMeasureAtPoint K ((c:ℂ)+(R:ℂ)*I) mu) :
    kappa/(10*Real.pi) ≤ (mu.map Subtype.val).real (K∩(ball c R \ ball c (R/M))) := by
  let A : Set ℝ := K∩(ball c R \ ball c (R/M))
  have hA : MeasurableSet A := hK.inter (measurableSet_ball.diff measurableSet_ball)
  have hmass := carrier_annulus_volume_lower hk hR hM hvol
  have hsub : A ⊆ Icc (c-2*R) (c+2*R) := by
    intro t ht
    have hsmall : |t-c| < R := by simpa only [mem_ball,Real.dist_eq] using ht.2.1
    have h := abs_lt.mp hsmall
    constructor <;> linarith
  have hpoisson := allocated_poisson_lower hA hR hsub hmass
  rw [upperHalfPlanePoissonIntegral_def] at hpoisson
  have hp : 0 < ((c:ℂ)+(R:ℂ)*I).im := by simpa using hR
  have hactual := actual_point_harmonic_measure_poisson_lower hK hpositive hp mu hmu hA
  have heq : K∩A=A := inter_eq_right.mpr inter_subset_left
  rw [heq] at hactual
  exact hpoisson.trans hactual

#print axioms carrier_annulus_volume_lower
#print axioms actual_point_harmonic_measure_annulus_lower

end Cantor.InverseSpectral.DirectCauchy
