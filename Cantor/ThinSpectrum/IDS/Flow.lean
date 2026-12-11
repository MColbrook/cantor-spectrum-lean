module

public import Cantor.ThinSpectrum.IDS.Parameter
public import Cantor.ThinSpectrum.ActualConjugacy
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Identifying parameter-differentiable flow with actual Hill monodromy

The canonical Dyson ODE uniqueness theorem identifies the flow with the
ordinary Cauchy data of the actual Hill solutions. This is the bridge from
the checked parameter variation identity to the manuscript's discriminant.
Canonical ODE uniqueness is reused from TauCeti, Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.IDS

open TauCeti

theorem continuous_coefficient_time {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ) :
    Continuous (coefficient V E) := by
  exact (continuous_coefficient hV).comp (continuous_const.prodMk continuous_id)

theorem pair_u_eq_flow {V : ℝ → ℝ} {E : ℝ}
    (hV : Continuous V) (p : RealSchrodingerPair V E) (t : ℝ) :
    (p.u t,p.du t)=firstOrderFlow V E t (p.u 0,p.du 0) := by
  have h := eq_dysonSeriesLeft_apply (continuous_coefficient_time hV E)
    (w := fun s => (p.u s,p.du s)) (fun s => by
      simpa only [coefficient_apply] using (p.deriv_u s).prodMk (p.deriv_du s)) t
  exact h

theorem pair_v_eq_flow {V : ℝ → ℝ} {E : ℝ}
    (hV : Continuous V) (p : RealSchrodingerPair V E) (t : ℝ) :
    (p.v t,p.dv t)=firstOrderFlow V E t (p.v 0,p.dv 0) := by
  have h := eq_dysonSeriesLeft_apply (continuous_coefficient_time hV E)
    (w := fun s => (p.v s,p.dv s)) (fun s => by
      simpa only [coefficient_apply] using (p.deriv_v s).prodMk (p.deriv_dv s)) t
  exact h

theorem hill_re_eq_flow {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hV : Continuous V) (hw : IsHillSolution (fun x => -V x) (E:ℂ) w) (t : ℝ) :
    ((w t).re,(deriv w t).re)=
      firstOrderFlow V E t ((w 0).re,(deriv w 0).re) := by
  exact pair_u_eq_flow hV (hillSolutionPair hw) t

theorem hill_im_eq_flow {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hV : Continuous V) (hw : IsHillSolution (fun x => -V x) (E:ℂ) w) (t : ℝ) :
    ((w t).im,(deriv w t).im)=
      firstOrderFlow V E t ((w 0).im,(deriv w 0).im) := by
  exact pair_v_eq_flow hV (hillSolutionPair hw) t

theorem firstOrderFlow_apply {V : ℝ → ℝ} (hV : Continuous V) (E t : ℝ)
    (v : PhaseSpace) :
    firstOrderFlow V E t v =
      ((realFundamental V E t) 0 0*v.1+(realFundamental V E t) 0 1*v.2,
       (realFundamental V E t) 1 0*v.1+(realFundamental V E t) 1 1*v.2) := by
  have hI := hill_re_eq_flow hV (isHillSolution_hillWI (-V) (E:ℂ)) t
  have hII := hill_re_eq_flow hV (isHillSolution_hillWII (-V) (E:ℂ)) t
  simp only [hillWI_zero hV.neg,deriv_hillWI_zero,hillWII_zero,
    deriv_hillWII_zero hV.neg,Complex.one_re,Complex.zero_re] at hI hII
  have hv : v=v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1) := by ext <;> simp
  rw [hv,map_add,map_smul,map_smul,← hI,← hII]
  ext <;> simp [realFundamental,smul_eq_mul,mul_comm]

#print axioms pair_u_eq_flow
#print axioms hill_re_eq_flow
#print axioms firstOrderFlow_apply

end Cantor.ThinSpectrum.IDS
