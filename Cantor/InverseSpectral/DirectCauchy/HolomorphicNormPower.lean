module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Actual subharmonicity of every positive power of a holomorphic norm

Jensen's proved integral inequality and the genuine harmonic ball mean
show that the exponential of a harmonic function is subharmonic. Away
from zeros, the canonical harmonic logarithm of the holomorphic norm
gives the claimed power. At a zero, the constant zero function touches
the continuous nonnegative power from below, which gives its actual
local submean inequality without differentiating that power at zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open scoped Topology

theorem harmonic_exp_subharmonicOn {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : HarmonicOnNhd u U) :
    SubharmonicOn (fun z => Real.exp (u z)) U := by
  have hus := hu.subharmonicOn
  have huc := hus.continuousOn
  have hec : ContinuousOn (fun z => Real.exp (u z)) U := Real.continuous_exp.comp_continuousOn huc
  refine ⟨hec,?_⟩
  intro x hx
  obtain ⟨epsilon,hepsilon,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  refine ((hus.frequently_le_setAverage x hx).and_eventually (Ioo_mem_nhdsGT hepsilon)).mono ?_
  intro r hr
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.2.le).trans hsub
  have hui : IntegrableOn u (ball x r) :=
    ((huc.mono hrU).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hei : IntegrableOn (Real.exp ∘ u) (ball x r) :=
    ((hec.mono hrU).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hJ := ConvexOn.map_set_average_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (measure_ball_pos volume x hr.2.1).ne' measure_ball_lt_top.ne
    (Eventually.of_forall (fun y => mem_univ (u y))) hui hei
  exact (Real.exp_le_exp.mpr hr.1).trans hJ

theorem holomorphic_norm_rpow_subharmonicOn {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {beta : ℝ} (hbeta : 0 < beta) :
    SubharmonicOn (fun z => ‖F z‖^beta) U := by
  have hfc : ContinuousOn (fun z => ‖F z‖^beta) U :=
    hF.continuousOn.norm.rpow_const (fun _ _ => Or.inr hbeta.le)
  refine ⟨hfc,?_⟩
  intro x hx
  by_cases hz : F x=0
  · have hzero : SubharmonicOn (fun _ : ℂ => (0:ℝ)) U := (harmonicOnNhd_const 0).subharmonicOn
    apply hzero.frequently_le_setAverage_of_le hU hfc
      (fun z _ => Real.rpow_nonneg (norm_nonneg _) _) hx
    simp only [hz,norm_zero,Real.zero_rpow hbeta.ne']
  · have hFa : AnalyticAt ℂ F x := hF.analyticAt (hU.mem_nhds hx)
    have hne : ∀ᶠy in 𝓝 x,F y≠0 := hFa.continuousAt.eventually_ne hz
    obtain ⟨V,hVsub,hVopen,hxV⟩ := _root_.mem_nhds_iff.mp (hne.and (hU.mem_nhds hx))
    have hL : HarmonicOnNhd (fun y => beta*Real.log ‖F y‖) V := by
      intro y hy
      have ha : AnalyticAt ℂ F y := hF.analyticAt (hU.mem_nhds (hVsub hy).2)
      simpa only [Pi.smul_apply,smul_eq_mul] using!
        (ha.harmonicAt_log_norm (hVsub hy).1).const_smul (c:=beta)
    have he := harmonic_exp_subharmonicOn hVopen hL
    have heq : EqOn (fun y => ‖F y‖^beta) (fun y => Real.exp (beta*Real.log ‖F y‖)) V := by
      intro y hy
      change ‖F y‖^beta=Real.exp (beta*Real.log ‖F y‖)
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr (hVsub hy).1)]
      congr 1
      ring
    exact (he.congr hVopen heq).frequently_le_setAverage x hxV

#print axioms harmonic_exp_subharmonicOn
#print axioms holomorphic_norm_rpow_subharmonicOn

end Cantor.InverseSpectral.DirectCauchy
