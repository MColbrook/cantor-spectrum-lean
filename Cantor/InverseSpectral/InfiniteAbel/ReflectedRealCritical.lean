module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Linear

/-! # A genuine reflected real critical point is a planar critical point

For a real differentiable function invariant under complex conjugation,
the derivative in the imaginary direction vanishes on the real axis.
If the actual real derivative also vanishes, its full real Frechet
derivative is zero. No concavity or nondegeneracy assertion is involved.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex
open scoped ComplexConjugate

theorem fderiv_eq_zero_of_reflected_real_deriv {f : ℂ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f (x : ℂ)) (hconj : ∀ z : ℂ, f (conj z) = f z)
    (hd : deriv (fun t : ℝ => f (t : ℂ)) x = 0) : fderiv ℝ f (x : ℂ) = 0 := by
  let A : ℂ →L[ℝ] ℝ := fderiv ℝ f (x : ℂ)
  have hreal : HasDerivAt (fun t : ℝ => f (t : ℂ)) (A 1) x := by
    convert! hf.hasFDerivAt.comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt using 1
  have hA1 : A 1 = 0 := hreal.deriv.symm.trans hd
  have hfc : HasFDerivAt f A (conj (x : ℂ)) := by simpa only [Complex.conj_ofReal] using hf.hasFDerivAt
  have hD := hfc.comp (x : ℂ) Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have heq : (fun z : ℂ => f (Complex.conjCLE z)) = f := funext hconj
  change HasFDerivAt (fun z : ℂ => f (Complex.conjCLE z)) (A.comp Complex.conjCLE.toContinuousLinearMap) (x : ℂ) at hD
  rw [heq] at hD
  have hAI := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) hD.fderiv
  change A I = A (Complex.conjCLE I) at hAI
  have hci : Complex.conjCLE I = -I := by simp
  rw [hci] at hAI
  rw [map_neg] at hAI
  have hAI0 : A I = 0 := by linarith
  apply ContinuousLinearMap.ext
  intro z
  change A z = 0
  have hz : z = z.re • (1 : ℂ)+z.im • I := by apply Complex.ext <;> simp
  rw [hz, map_add, map_smul, map_smul, hA1, hAI0]
  simp

#print axioms fderiv_eq_zero_of_reflected_real_deriv

end Cantor.InverseSpectral.InfiniteAbel
