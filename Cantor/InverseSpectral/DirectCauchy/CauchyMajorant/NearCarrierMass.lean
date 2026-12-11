module

public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicPoissonLower
public import Cantor.InverseSpectral.DirectCauchy.MeasurableHarmonicExtension

/-! # Actual harmonic mass near an upper point's closest carrier point

The literal carrier volume and Poisson lower comparison give the exact
bound eta/(5*pi) whenever the horizontal offset is at most the height.
Consequently any nonnegative integrable boundary datum which dominates
A on that carrier ball has harmonic value at least eta*A/(5*pi).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

theorem point_harmonic_measure_near_carrier_ball_lower {K : Set ℝ} (hK : MeasurableSet K)
    (hpositive : ∀f : C(K,ℝ),(∀x,0≤f x) →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    {c x r eta : ℝ} (hr : 0<r) (hxc : |x-c|≤r)
    (hvol : eta*r≤volume.real (K∩ball c r))
    (mu : Measure K) (hmu : IsHarmonicMeasureAtPoint K ((x:ℂ)+(r:ℂ)*I) mu) :
    eta/(5*Real.pi)≤(mu.map Subtype.val).real (ball c r) := by
  have hA : MeasurableSet (K∩ball c r) := hK.inter measurableSet_ball
  have hsub : K∩ball c r⊆Icc (x-2*r) (x+2*r) := by
    intro t ht
    have htc : |t-c|<r := by simpa only [mem_ball,Real.dist_eq] using ht.2
    have htx : |t-x|≤2*r := by
      calc
        |t-x|=|(t-c)+(c-x)| := by congr 1;ring
        _≤|t-c|+|c-x| := abs_add_le _ _
        _≤2*r := by rw [abs_sub_comm c x];linarith
    have h := abs_le.mp htx
    constructor <;> linarith
  have hpoisson := allocated_poisson_lower hA hr hsub
    (show (2*eta)*r/2≤volume.real (K∩ball c r) by linarith)
  have hp : 0<((x:ℂ)+(r:ℂ)*I).im := by simpa using hr
  have hactual := actual_point_harmonic_measure_poisson_lower hK hpositive hp mu hmu
    (F:=ball c r) measurableSet_ball
  have hcoeff : (2*eta)/(10*Real.pi)=eta/(5*Real.pi) := by ring
  rw [hcoeff,upperHalfPlanePoissonIntegral_def] at hpoisson
  exact hpoisson.trans hactual

theorem boundary_integral_lower_of_near_carrier_ball {K : Set ℝ} (hK : MeasurableSet K)
    (hpositive : ∀f : C(K,ℝ),(∀x,0≤f x) →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    {c x r eta A : ℝ} (hr : 0<r) (hxc : |x-c|≤r)
    (hvol : eta*r≤volume.real (K∩ball c r))
    (mu : Measure K) (hmu : IsHarmonicMeasureAtPoint K ((x:ℂ)+(r:ℂ)*I) mu)
    {g : K→ℝ} (hg : Integrable g mu) (hg0 : ∀t,0≤g t) (hA : 0≤A)
    (hgb : ∀t : K,t.val∈ball c r → A≤g t) :
    eta/(5*Real.pi)*A≤∫t,g t∂mu := by
  letI : IsProbabilityMeasure mu := hmu.1
  let S : Set K := Subtype.val ⁻¹' ball c r
  have hS : MeasurableSet S := measurable_subtypeVal measurableSet_ball
  have hineq : (∫t,S.indicator (fun _ => A) t∂mu)≤∫t,g t∂mu := by
    apply integral_mono_ae ((integrable_const A).indicator hS) hg
    apply Eventually.of_forall
    intro t
    by_cases ht : t∈S
    · simpa only [indicator_of_mem ht] using hgb t ht
    · simpa only [indicator_of_notMem ht] using hg0 t
  have hmap : (mu.map Subtype.val).real (ball c r)=mu.real S := by
    simp only [Measure.real,Measure.map_apply measurable_subtypeVal measurableSet_ball,S]
  have hmass := point_harmonic_measure_near_carrier_ball_lower hK hpositive hr hxc hvol mu hmu
  rw [hmap] at hmass
  have hmassA := mul_le_mul_of_nonneg_right hmass hA
  have hval : (∫t,S.indicator (fun _ => A) t∂mu)=mu.real S*A := by
    rw [integral_indicator hS]
    simp only [setIntegral_const,smul_eq_mul]
  rw [hval] at hineq
  exact hmassA.trans hineq

#print axioms point_harmonic_measure_near_carrier_ball_lower
#print axioms boundary_integral_lower_of_near_carrier_ball

end Cantor.InverseSpectral.DirectCauchy
