module

public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Ring

/-! # Actual complex-energy Schrödinger fundamental solutions

The coefficient is literally `[[0,1],[V(t)-z,0]]`. Canonical Tau Ceti Dyson
existence, uniqueness and joint parameter continuity construct the actual
fundamental solutions. The real first-order coefficient template follows
`Cantor.ThinSpectrum.IDS.Parameter` (interval_merging AI agent); here the
energy and solutions are genuinely complex.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.ComplexFundamental

open TauCeti

abbrev PhaseSpace := ℂ × ℂ

def freeCoefficient : PhaseSpace →L[ℝ] PhaseSpace :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (0 : PhaseSpace →L[ℝ] ℂ)

def positionCoefficient : PhaseSpace →L[ℝ] PhaseSpace :=
  (0 : PhaseSpace →L[ℝ] ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)

def coefficient (V : ℝ → ℝ) (z : ℂ) (t : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  freeCoefficient+((V t : ℂ)-z) • positionCoefficient

@[simp] theorem coefficient_apply (V : ℝ → ℝ) (z : ℂ) (t : ℝ) (v : PhaseSpace) :
    coefficient V z t v=(v.2,((V t : ℂ)-z)*v.1) := by
  simp [coefficient,freeCoefficient,positionCoefficient,smul_eq_mul]

theorem continuous_coefficient {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (Function.uncurry (coefficient V)) := by
  change Continuous (fun p : ℂ × ℝ => freeCoefficient+((V p.2 : ℂ)-p.1) • positionCoefficient)
  exact continuous_const.add (((Complex.continuous_ofReal.comp (hV.comp continuous_snd)).sub
    continuous_fst).smul continuous_const)

theorem continuous_coefficient_time {V : ℝ → ℝ} (hV : Continuous V) (z : ℂ) :
    Continuous (coefficient V z) :=
  (continuous_coefficient hV).comp (continuous_const.prodMk continuous_id)

theorem coefficient_smul (V : ℝ → ℝ) (z : ℂ) (t : ℝ) (a : ℂ) (v : PhaseSpace) :
    coefficient V z t (a • v)=a • coefficient V z t v := by
  simp only [coefficient_apply,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  congr 1
  ring

def flow (V : ℝ → ℝ) (z : ℂ) (t : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  dysonSeriesLeft (coefficient V z) t

theorem continuous_flow {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (fun p : ℂ × ℝ => flow V p.1 p.2) :=
  continuous_parametric_dysonSeriesLeft (continuous_coefficient hV)

theorem hasDerivAt_flow_apply {V : ℝ → ℝ} (hV : Continuous V) (z : ℂ)
    (v : PhaseSpace) (t : ℝ) :
    HasDerivAt (fun x => flow V z x v) (coefficient V z t (flow V z t v)) t :=
  hasDerivAt_dysonSeriesLeft_apply (continuous_coefficient_time hV z) v t

theorem flow_smul {V : ℝ → ℝ} (hV : Continuous V) (z : ℂ) (t : ℝ)
    (a : ℂ) (v : PhaseSpace) : flow V z t (a • v)=a • flow V z t v := by
  have h := eq_dysonSeriesLeft_apply (continuous_coefficient_time hV z)
    (w := fun x => a • flow V z x v) (fun x => by
      simpa only [coefficient_smul] using (hasDerivAt_flow_apply hV z v x).fun_const_smul a) t
  simpa only [flow,dysonSeriesLeft_zero,ContinuousLinearMap.one_apply] using h.symm

def cosine (V : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ := (flow V z t (1,0)).1

def sine (V : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ := (flow V z t (0,1)).1

theorem continuous_cosine {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (fun p : ℂ × ℝ => cosine V p.1 p.2) :=
  ((continuous_flow hV).clm_apply continuous_const).fst

theorem continuous_sine {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (fun p : ℂ × ℝ => sine V p.1 p.2) :=
  ((continuous_flow hV).clm_apply continuous_const).fst

theorem flow_apply_fst {V : ℝ → ℝ} (hV : Continuous V) (z : ℂ) (t : ℝ) (v : PhaseSpace) :
    (flow V z t v).1=cosine V z t*v.1+sine V z t*v.2 := by
  have hv : v=v.1 • ((1 : ℂ),0)+v.2 • ((0 : ℂ),1) := by ext <;> simp
  rw [hv,map_add,flow_smul hV,flow_smul hV]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,cosine,sine]
  ring

theorem solution_eq_cosine_add_sine {V : ℝ → ℝ} {z : ℂ} {u du : ℝ → ℂ}
    (hV : Continuous V) (hu : ∀x, HasDerivAt u (du x) x)
    (hdu : ∀x, HasDerivAt du (((V x : ℂ)-z)*u x) x) (t : ℝ) :
    u t=cosine V z t*u 0+sine V z t*du 0 := by
  have h := eq_dysonSeriesLeft_apply (continuous_coefficient_time hV z)
    (w := fun x => (u x,du x)) (fun x => by
      simpa only [coefficient_apply] using (hu x).prodMk (hdu x)) t
  have hfst := congrArg Prod.fst h
  exact hfst.trans (flow_apply_fst hV z t (u 0,du 0))

#print axioms coefficient_apply
#print axioms continuous_coefficient
#print axioms continuous_coefficient_time
#print axioms coefficient_smul
#print axioms continuous_flow
#print axioms hasDerivAt_flow_apply
#print axioms flow_smul
#print axioms continuous_cosine
#print axioms continuous_sine
#print axioms flow_apply_fst
#print axioms solution_eq_cosine_add_sine

end Cantor.InverseSpectral.Realization.ComplexFundamental
