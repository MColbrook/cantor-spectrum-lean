module

public import Cantor.InverseSpectral.DirectCauchy.NTMaximum.PoissonDeficit

/-! # A positive-area subball transfers a uniform deficit to its centre

This uses the actual full-radius ball mean inequality. The area ratio
of radii r/4 and r is 1/16; no pointwise harmonic Harnack assumption
is made for the subharmonic function.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open scoped Topology ENNReal

theorem subharmonic_centre_deficit_of_subball {u : ℂ→ℝ} {p q : ℂ} {r M delta : ℝ}
    (hr : 0<r) (hq : dist q p≤r/2)
    (hu : SubharmonicOn u (ball p r)) (huc : ContinuousOn u (closedBall p r))
    (hub : ∀z∈ball p r,u z≤M)
    (hcap : ∀z∈ball q (r/4),u z≤M-delta) :
    u p≤M-delta/16 := by
  have hsub : ball q (r/4)⊆ball p r := by
    intro z hz
    have hh := dist_triangle z q p
    have hz' : dist z q<r/4 := hz
    change dist z p<r
    linarith
  have hui : IntegrableOn u (ball p r) :=
    (huc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  letI : IsFiniteMeasure (volume.restrict (ball p r)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using (measure_ball_lt_top : volume (ball p r)<∞)⟩
  have hdi : IntegrableOn (fun z => M-u z) (ball p r) := (integrable_const M).sub hui
  have hcapInt : volume.real (ball q (r/4))*delta≤∫z in ball q (r/4),M-u z := by
    have hh := setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
      (c:=delta) (fun z hz => by linarith [hcap z hz]) (hdi.mono_set hsub)
    simpa only [mul_comm] using hh
  have hwhole : (∫z in ball q (r/4),M-u z)≤∫z in ball p r,M-u z :=
    setIntegral_mono_set hdi (ae_restrict_of_forall_mem measurableSet_ball
      (fun z hz => sub_nonneg.mpr (hub z hz))) hsub.eventuallySubset
  have hmean := subharmonic_mul_le_ball_integral (mu:=volume) hu huc
  have heq : (∫z in ball p r,M-u z)=volume.real (ball p r)*M-(∫z in ball p r,u z) := by
    rw [integral_sub (integrable_const M) hui]
    simp only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
  have hvol : volume.real (ball q (r/4))=volume.real (ball p r)/16 := by
    simp only [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0≤r),
      ENNReal.toReal_ofReal (by positivity : 0≤r/4),ENNReal.coe_toReal,NNReal.coe_real_pi]
    ring
  have hpos : 0<volume.real (ball p r) := measureReal_ball_pos volume p hr
  have hmul : volume.real (ball p r)*u p≤volume.real (ball p r)*(M-delta/16) := by
    rw [heq] at hwhole
    rw [hvol] at hcapInt
    nlinarith
  exact le_of_mul_le_mul_left hmul hpos

#print axioms subharmonic_centre_deficit_of_subball

end Cantor.InverseSpectral.DirectCauchy
