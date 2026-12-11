module

public import Cantor.InverseSpectral.Realization.FiniteKernel
import all Mathlib.Basic.Complex.Basic

/-! # Exact scalar resolvent expansion with constructed continuous coefficients

The actual Green kernel and the actual L² matrix-element theorem are used.
Compact support justifies each integral split; Mathlib's product integral
identity gives the two separated coefficients. The third is the actual
integrated continuous cross kernel.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open MeasureTheory Set
open scoped InnerProductSpace

variable {N : ℕ} (D : FiniteGapData N)

theorem integrable_mul_compact {g f : ℝ → ℂ} (hg : Continuous g)
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun x : ℝ => g x*f x) := by
  convert! (hg.mul hf).integrable_of_hasCompactSupport (μ := volume) hfs.mul_left using 1

theorem integral_finiteGreenKernel_coefficients {z : ℂ} (hz : 0<z.im)
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    (∫p : ℝ × ℝ, star (f p.1)*
      Cantor.Operators.weylGreenKernel (D.leftWeylSolution z) (D.leftWeylDerivative z)
        (D.rightWeylSolution z) (D.rightWeylDerivative z) p*f p.2 ∂(volume.prod volume)) =
      D.initialGreenValue z*ComplexFundamental.cosineCoefficient
        (D.finiteTracePotential (physicalDirection N)) f z+
      D.initialWeylValue z*ComplexFundamental.sineCoefficient
        (D.finiteTracePotential (physicalDirection N)) f z+
      ComplexFundamental.crossCoefficient (D.finiteTracePotential (physicalDirection N)) f z := by
  let V : ℝ → ℝ := D.finiteTracePotential (physicalDirection N)
  have hc0 : Continuous (fun x : ℝ => D.finiteCosine z x) :=
    D.continuous_finiteCosine.comp (f := fun x : ℝ => (z,x))
      ((continuous_const : Continuous (fun _ : ℝ => z)).prodMk continuous_id)
  have hs0 : Continuous (fun x : ℝ => D.finiteSine z x) :=
    D.continuous_finiteSine.comp (f := fun x : ℝ => (z,x))
      ((continuous_const : Continuous (fun _ : ℝ => z)).prodMk continuous_id)
  have hc : Continuous (ComplexFundamental.cosine V z) := by
    simpa only [finiteCosine,V] using hc0
  have hs : Continuous (ComplexFundamental.sine V z) := by
    simpa only [finiteSine,V] using hs0
  have hbar : HasCompactSupport (fun x => star (f x)) := hfs.comp_left (by simp : star (0:ℂ)=0)
  have hcs : Integrable (fun x : ℝ => ComplexFundamental.cosine V z x*star (f x)) :=
    integrable_mul_compact (g := ComplexFundamental.cosine V z) (f := fun x => star (f x)) hc hf.star hbar
  have hcf : Integrable (fun x : ℝ => ComplexFundamental.cosine V z x*f x) :=
    integrable_mul_compact (g := ComplexFundamental.cosine V z) (f := f) hc hf hfs
  have hss : Integrable (fun x : ℝ => ComplexFundamental.sine V z x*star (f x)) :=
    integrable_mul_compact (g := ComplexFundamental.sine V z) (f := fun x => star (f x)) hs hf.star hbar
  have hsf : Integrable (fun x : ℝ => ComplexFundamental.sine V z x*f x) :=
    integrable_mul_compact (g := ComplexFundamental.sine V z) (f := f) hs hf hfs
  let P (p : ℝ × ℝ) : ℂ :=
    (ComplexFundamental.cosine V z p.1*star (f p.1))*(ComplexFundamental.cosine V z p.2*f p.2)
  let Q (p : ℝ × ℝ) : ℂ :=
    (ComplexFundamental.sine V z p.1*star (f p.1))*(ComplexFundamental.sine V z p.2*f p.2)
  let H (p : ℝ × ℝ) : ℂ := ComplexFundamental.crossTerm V z p.1 p.2*star (f p.1)*f p.2
  let K (p : ℝ × ℝ) : ℂ := star (f p.1)*
    Cantor.Operators.weylGreenKernel (D.leftWeylSolution z) (D.leftWeylDerivative z)
      (D.rightWeylSolution z) (D.rightWeylDerivative z) p*f p.2
  have hP : Integrable (fun p => D.initialGreenValue z*P p) (volume.prod volume) :=
    (hcs.mul_prod hcf).const_mul _
  have hQ : Integrable (fun p => (D.initialWeylValue z/2)*Q p) (volume.prod volume) :=
    (hss.mul_prod hsf).const_mul _
  have hK : Integrable K (volume.prod volume) :=
    Cantor.Operators.integrable_weylGreenKernel_compact_forcing
      (continuous_iff_continuousAt.mpr (fun x => (D.hasDerivAt_leftWeylSolution hz.ne' x).continuousAt))
      (continuous_iff_continuousAt.mpr (fun x => (D.hasDerivAt_rightWeylSolution hz.ne' x).continuousAt)) hf hfs
  have hexp (p : ℝ × ℝ) : K p=D.initialGreenValue z*P p+(D.initialWeylValue z/2)*Q p+H p := by
    dsimp only [K,P,Q,H]
    rw [← D.finiteGreenKernel_eq_weylGreenKernel,D.finiteGreenKernel_decomposition hz]
    change star (f p.1)*(_)*f p.2=_
    dsimp only [finiteCosine,finiteSine,V]
    ring
  have hH : Integrable H (volume.prod volume) := by
    apply ((hK.sub hP).sub hQ).congr
    exact Filter.Eventually.of_forall (fun p => by
      simp only [Pi.sub_apply]
      rw [hexp]
      ring)
  change (∫p : ℝ × ℝ, K p ∂(volume.prod volume))=_
  simp_rw [hexp]
  have hadd := integral_add (hP.add hQ) hH
  have haddPQ := integral_add hP hQ
  simp only [Pi.add_apply] at hadd haddPQ
  rw [hadd,haddPQ,integral_const_mul,integral_const_mul]
  dsimp only [P,Q]
  rw [integral_prod_mul (fun x : ℝ => ComplexFundamental.cosine V z x*star (f x))
    (fun x : ℝ => ComplexFundamental.cosine V z x*f x),
    integral_prod_mul (fun x : ℝ => ComplexFundamental.sine V z x*star (f x))
    (fun x : ℝ => ComplexFundamental.sine V z x*f x)]
  dsimp only [ComplexFundamental.cosineCoefficient,ComplexFundamental.sineCoefficient,
    ComplexFundamental.crossCoefficient,V,H]
  ring

theorem finite_neg_inner_resolvent_expansion {z : ℂ} (hz : 0<z.im)
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (fL : Cantor.Operators.L2Space ℝ) (hfae : fL =ᵐ[volume] f) :
    -⟪fL,(Cantor.Operators.schrodinger (D.finiteTracePotential (physicalDirection N))).resolvent z fL⟫_ℂ =
      D.initialGreenValue z*ComplexFundamental.cosineCoefficient
        (D.finiteTracePotential (physicalDirection N)) f z+
      D.initialWeylValue z*ComplexFundamental.sineCoefficient
        (D.finiteTracePotential (physicalDirection N)) f z+
      ComplexFundamental.crossCoefficient (D.finiteTracePotential (physicalDirection N)) f z := by
  rw [Cantor.Operators.neg_inner_resolvent_eq_weylGreenKernel
    (D.finiteTracePotential (physicalDirection N)) hz.ne'
    (D.hasDerivAt_leftWeylSolution hz.ne') (D.hasDerivAt_leftWeylDerivative hz.ne')
    (D.hasDerivAt_rightWeylSolution hz.ne') (D.hasDerivAt_rightWeylDerivative hz.ne')
    (D.finiteWeylWronskian_ne_zero hz) (D.leftWeylSolution_memLp hz).1
    (D.rightWeylSolution_memLp hz).1 hf hfs fL hfae]
  exact D.integral_finiteGreenKernel_coefficients hz hf hfs

#print axioms integral_finiteGreenKernel_coefficients
#print axioms finite_neg_inner_resolvent_expansion
#print axioms integrable_mul_compact

end Cantor.InverseSpectral.Realization.FiniteGapData
