module

public import Cantor.EuclideanTensor.OperatorScaleAC
public import Cantor.AlmostPeriodic.Operations
public import Cantor.Operators.Perturbation
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-! Exact actual constant-potential spectral translation in every dimension. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators TauCeti MeasureTheory
open scoped BoundedContinuousFunction

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem potentialOp_constant_apply (c : ℝ) (f : L2Space E) :
    potentialOp (BoundedContinuousFunction.const E c) f=(c:ℂ) • f := by
  apply Lp.ext
  filter_upwards [potentialOp_ae (BoundedContinuousFunction.const E c) f,Lp.coeFn_smul (c:ℂ) f]
    with x hp hs
  rw [hp,hs]
  rfl

theorem schrodinger_sub_constant_eq_subScalar (V : E→ᵇℝ) (c : ℝ) :
    schrodinger (V-BoundedContinuousFunction.const E c)=(schrodinger V).subScalar (c:ℂ) := by
  apply LinearPMap.ext (f:=schrodinger (V-BoundedContinuousFunction.const E c))
    (g:=(schrodinger V).subScalar (c:ℂ)) (by rw [LinearPMap.subScalar_domain];rfl)
  intro f hf hg
  have hg' : f ∈ h2Domain E := by
    simpa only [LinearPMap.subScalar_domain,schrodinger_domain] using hg
  rw [LinearPMap.subScalar_apply]
  change negativeLaplacian E ⟨f,hf⟩+potentialOp (V-BoundedContinuousFunction.const E c) f=
    (negativeLaplacian E ⟨f,hg'⟩+potentialOp V f)-(c:ℂ) • f
  rw [potentialOp_sub,sub_apply,potentialOp_constant_apply]
  abel

theorem mem_schrodingerSpectrum_sub_constant_iff (V : E→ᵇℝ) (c x : ℝ) :
    x ∈ schrodingerSpectrum (V-BoundedContinuousFunction.const E c) ↔ x+c ∈ schrodingerSpectrum V := by
  change (x:ℂ) ∈ complexSpectrum (schrodinger (V-BoundedContinuousFunction.const E c)) ↔
    ((x+c:ℝ):ℂ) ∈ complexSpectrum (schrodinger V)
  rw [complexSpectrum_eq_canonical,complexSpectrum_eq_canonical,
    schrodinger_sub_constant_eq_subScalar,LinearPMap.mem_spectrum_iff,LinearPMap.mem_spectrum_iff]
  simpa only [Complex.ofReal_add] using not_congr
    (LinearPMap.mem_resolventSet_subScalar_iff (A:=schrodinger V) (omega:=(c:ℂ)) (lambda:=(x:ℂ)))

#print axioms schrodinger_sub_constant_eq_subScalar
#print axioms mem_schrodingerSpectrum_sub_constant_iff

end Cantor.EuclideanTensor
