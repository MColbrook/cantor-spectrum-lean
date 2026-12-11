module

public import Cantor.InverseSpectral.DirectCauchy.WeightedHolderAverage
public import Cantor.InverseSpectral.DirectCauchy.RelativeA1StrongIntegrability

/-! # Literal Bochner weighted Holder from the actual same-ball gain

The genuine ENNReal Holder estimate is converted to actual finite
Bochner integrals on real balls. The measure mass cancels exactly;
no formal or numerical integral substitute is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal NNReal

theorem real_weighted_holder_cross {w g : ℝ→ℝ} {c r p q : ℝ}
    (hwm : Measurable w) (hgm : Measurable g) (hw0 : ∀t,0≤w t) (hg0 : ∀t,0≤g t)
    (hpq : p.HolderConjugate q) (hr : 0<r)
    (hwi : IntegrableOn w (ball c r))
    (hgqi : IntegrableOn (fun t => g t^q) (ball c r))
    (hwgi : IntegrableOn (fun t => w t*g t) (ball c r))
    {C : ℝ≥0∞} (hC : C<⊤)
    (hRH : (⨍⁻t in ball c r,ENNReal.ofReal (w t)^p)≤
      C*(⨍⁻t in ball c r,ENNReal.ofReal (w t))^p) :
    (∫t in ball c r,w t*g t)≤
      C.toReal^(1/p)*((∫t in ball c r,g t^q)/(2*r))^(1/q)*(∫t in ball c r,w t) := by
  have hp0 : 0<p := hpq.pos
  have hq0 : 0<q := hpq.symm.pos
  have ht := setLAverage_weighted_holder_of_reverse_holder volume (ball c r) hpq
    hwm.ennreal_ofReal hgm.ennreal_ofReal hRH
  have hprod : (fun t => ENNReal.ofReal (w t)*ENNReal.ofReal (g t))=
      (fun t => ENNReal.ofReal (w t*g t)) := by
    funext t
    exact (ENNReal.ofReal_mul (hw0 t)).symm
  have hgpow : (fun t => ENNReal.ofReal (g t)^q)=
      (fun t => ENNReal.ofReal (g t^q)) := by
    funext t
    exact ENNReal.ofReal_rpow_of_nonneg (hg0 t) hpq.symm.nonneg
  rw [hprod,hgpow,
    real_ball_laverage_ofReal hr hwgi (fun t => mul_nonneg (hw0 t) (hg0 t)),
    real_ball_laverage_ofReal hr hgqi (fun t => Real.rpow_nonneg (hg0 t) q),
    real_ball_laverage_ofReal hr hwi hw0] at ht
  have htwo : 0<2*r := by positivity
  have hwgavg : 0≤(∫t in ball c r,w t*g t)/(2*r) :=
    div_nonneg (integral_nonneg (fun t => mul_nonneg (hw0 t) (hg0 t))) htwo.le
  have hgqavg : 0≤(∫t in ball c r,g t^q)/(2*r) :=
    div_nonneg (integral_nonneg (fun t => Real.rpow_nonneg (hg0 t) q)) htwo.le
  have hwavg : 0≤(∫t in ball c r,w t)/(2*r) :=
    div_nonneg (integral_nonneg hw0) htwo.le
  have hright : C^(1/p)*ENNReal.ofReal ((∫t in ball c r,g t^q)/(2*r))^(1/q)*
      ENNReal.ofReal ((∫t in ball c r,w t)/(2*r))≠⊤ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity : 0≤1/p) hC.ne
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity : 0≤1/q) ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hright ht
  simp only [ENNReal.toReal_mul,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal hwgavg,
    ENNReal.toReal_ofReal hgqavg,ENNReal.toReal_ofReal hwavg] at hreal
  calc
    (∫t in ball c r,w t*g t)≤
        (C.toReal^(1/p)*((∫t in ball c r,g t^q)/(2*r))^(1/q)*((∫t in ball c r,w t)/(2*r)))*(2*r) :=
      (div_le_iff₀ htwo).mp hreal
    _=C.toReal^(1/p)*((∫t in ball c r,g t^q)/(2*r))^(1/q)*(∫t in ball c r,w t) := by
      rw [mul_assoc,div_mul_cancel₀ _ htwo.ne']

#print axioms real_weighted_holder_cross

end Cantor.InverseSpectral.DirectCauchy
