module

public import Cantor.InverseSpectral.DirectCauchy.VerticalCauchyJump
public import Cantor.InverseSpectral.InfiniteAbel.DenjoyConnected
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The literal carrier Cauchy transform is holomorphic off its carrier

The actual positive separation from a closed real carrier bounds the
resolvent kernel locally. TauCeti's canonical dominated parametric
integral theorem then proves actual holomorphy, including inside the
real gaps. No holomorphy or integral-interchange premise is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem differentiableOn_carrier_cauchy_integral {K : Set ℝ} (hK : IsClosed K)
    {f : ℝ→ℂ} (hf : IntegrableOn f K) :
    DifferentiableOn ℂ (fun w : ℂ => ∫t in K,f t/((t:ℂ)-w)) (realCarrier K)ᶜ := by
  intro w0 hw0
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp (isClosed_realCarrier hK).isOpen_compl w0 hw0
  have hr2 : 0<r/2 := half_pos hr
  have hsep (t : ℝ) (ht : t∈K) : r≤‖(t:ℂ)-w0‖ := by
    by_contra! hlt
    exact hrU (mem_ball.mpr (by simpa only [dist_eq_norm] using hlt)) ⟨by simp,by simpa using ht⟩
  have hnear {w : ℂ} (hw : w∈ball w0 (r/2)) (t : ℝ) (ht : t∈K) :
      r/2≤‖(t:ℂ)-w‖ := by
    have htri : ‖(t:ℂ)-w0‖≤‖(t:ℂ)-w‖+‖w-w0‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le ((t:ℂ)-w) (w-w0)
    have hdist : ‖w-w0‖<r/2 := by simpa only [mem_ball,dist_eq_norm] using hw
    linarith [hsep t ht]
  have hne {w : ℂ} (hw : w∈ball w0 (r/2)) (t : ℝ) (ht : t∈K) : (t:ℂ)-w≠0 :=
    norm_pos_iff.mp (hr2.trans_le (hnear hw t ht))
  refine (hasDerivAt_integral_of_dominated_of_differentiableOn
    (μ:=volume.restrict K) (U:=ball w0 (r/2)) (bound:=fun t : ℝ => ‖f t‖/(r/2))
    isOpen_ball (mem_ball_self hr2)
    (fun w _ => hf.aestronglyMeasurable.div₀
      (by fun_prop : Measurable (fun t : ℝ => (t:ℂ)-w)).aestronglyMeasurable)
    ?_ (hf.norm.div_const _) ?_).differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht w hw
    change ‖f t/((t:ℂ)-w)‖≤‖f t‖/(r/2)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr2 (hnear hw t ht)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    intro w hw
    exact ((differentiableAt_const _).div
      ((differentiableAt_const _).sub differentiableAt_id) (hne hw t ht)).differentiableWithinAt

theorem differentiableOn_boundaryCauchyIntegral {K : Set ℝ} (hK : IsClosed K)
    {plus minus : ℝ→ℂ} (hp : IntegrableOn plus K) (hm : IntegrableOn minus K) :
    DifferentiableOn ℂ (boundaryCauchyIntegral K plus minus) (realCarrier K)ᶜ := by
  exact (differentiableOn_carrier_cauchy_integral hK (hp.sub hm)).const_mul _

#print axioms differentiableOn_carrier_cauchy_integral
#print axioms differentiableOn_boundaryCauchyIntegral

end Cantor.InverseSpectral.DirectCauchy
