module

public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.Pointwise
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.VerticalTrace

/-! # The source carrier modulus from actual Cauchy and Green traces

An elementary limit lemma preserves the cross-multiplied identity.
Division occurs only after the actual positive base density is supplied.
The two half-plane boundary values are handled separately.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology

theorem norm_sq_of_cauchy_modulus_limits {ι : Type*} {l : Filter ι} [NeBot l]
    {F B D : ι→ℂ} {R N : ι→ℝ} {f : ℂ} {w v : ℝ}
    (hw : 0<w) (hv : 0≤v)
    (hF : Tendsto F l (𝓝 f))
    (hB : Tendsto B l (𝓝 (I*(Real.pi*w : ℂ))))
    (hD : Tendsto D l (𝓝 (I*(Real.pi*v : ℂ))))
    (hR : Tendsto R l (𝓝 0)) (hN : Tendsto N l (𝓝 0))
    (heq : ∀ᶠz in l,‖F z‖^2*‖B z‖=‖D z‖*Real.exp (R z+N z)) :
    ‖f‖^2=v/w := by
  have hl := (hF.norm.pow 2).mul hB.norm
  have hr := hD.norm.mul (Real.continuous_exp.continuousAt.tendsto.comp (hR.add hN))
  have he := tendsto_nhds_unique_of_eventuallyEq hl hr heq
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le,abs_of_nonneg hw.le,
    abs_of_nonneg hv,zero_add,Real.exp_zero,mul_one] at he
  apply (eq_div_iff hw.ne').mpr
  apply mul_left_cancel₀ Real.pi_ne_zero
  linear_combination he

#print axioms norm_sq_of_cauchy_modulus_limits

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem sourceCompactBranch_boundary_modulus_of_traces
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {mu : Measure (compactSpectrum E)} (nu : Measure ℝ)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    {w v : ℝ→ℝ} {fplus fminus : ℝ→ℂ}
    (hw : ∀ᵐt∂volume.restrict (compactSpectrum E),0<w t)
    (hv : ∀ᵐt∂volume.restrict (compactSpectrum E),0≤v t)
    (hB : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (resolventTransform (compactCauchyMeasure mu)) t (I*(Real.pi*w t : ℂ)) ∧
      HasLowerNontangentialTrace (resolventTransform (compactCauchyMeasure mu)) t (-(I*(Real.pi*w t : ℂ))))
    (hD : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (resolventTransform nu) t (I*(Real.pi*v t : ℂ)) ∧
      HasLowerNontangentialTrace (resolventTransform nu) t (-(I*(Real.pi*v t : ℂ))))
    (hF : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fplus t) ∧
      HasLowerNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fminus t)) :
    ∀ᵐt∂volume.restrict (compactSpectrum E),‖fplus t‖^2=v t/w t ∧ ‖fminus t‖^2=v t/w t := by
  filter_upwards [hw,hv,hB,hD,hF,d.compact_sourceGreenLogs_two_sided_zero hE hmin hU theta]
    with t htw htv htB htD htF htG
  have hVertPlus := upper_vertical_tendsto_cone t zero_lt_one
  have hVertMinus := lower_vertical_tendsto_cone t zero_lt_one
  have hp (y : ℝ) (hy : 0<y) : (((t : ℂ)+(y : ℂ)*I) : ℂ).im≠0 := by
    simpa only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using hy.ne'
  have hm (y : ℝ) (hy : 0<y) : (((t : ℂ)-(y : ℂ)*I) : ℂ).im≠0 := by
    simpa only [sub_im,ofReal_im,mul_I_im,ofReal_re,zero_sub] using neg_ne_zero.mpr hy.ne'
  constructor
  · apply norm_sq_of_cauchy_modulus_limits htw htv
      ((htF.1 1 zero_lt_one).comp hVertPlus)
      ((htB.1 1 zero_lt_one).comp hVertPlus)
      ((htD.1 1 zero_lt_one).comp hVertPlus)
      ((htG.1 1 zero_lt_one).1.comp hVertPlus)
      ((htG.1 1 zero_lt_one).2.comp hVertPlus)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact d.sourceCompactBranch_cauchy_modulus_identity hE hmin hU hgap theta nu hprod (hp y hy)
  · have hFminus := ((htF.2 1 zero_lt_one).comp hVertMinus).neg
    have hBminus := ((htB.2 1 zero_lt_one).comp hVertMinus).neg
    have hDminus := ((htD.2 1 zero_lt_one).comp hVertMinus).neg
    simp only [neg_neg] at hBminus hDminus
    have he := norm_sq_of_cauchy_modulus_limits htw htv hFminus hBminus hDminus
      ((htG.2 1 zero_lt_one).1.comp hVertMinus)
      ((htG.2 1 zero_lt_one).2.comp hVertMinus) ?_
    · simpa only [norm_neg] using he
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simpa only [Function.comp_def,Pi.neg_apply,norm_neg] using
        d.sourceCompactBranch_cauchy_modulus_identity hE hmin hU hgap theta nu hprod (hm y hy)

#print axioms sourceCompactBranch_boundary_modulus_of_traces

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
